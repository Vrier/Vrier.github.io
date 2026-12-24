/* Copied unchanged from Vrier/compose compose/engine.js at commit ecd5309 (COMPOSE v1.5.0),
   for the homepage demo (compose/demo.html). To refresh: copy the file again. */
/* ===========================================================================
   COMPOSE — semantic engine
   Parser, capture-avoiding substitution, beta-reduction, alpha-equivalence,
   light type inference, and pretty-printers (unicode + journal-style HTML).
   Framework-agnostic; attached to window.LC.
   AST nodes:
     {t:'sym',  name}                      identifier (var / const / predicate)
     {t:'lam',  v, body}                    lambda abstraction
     {t:'app',  fn, arg}                    application
     {t:'not',  e}                          negation
     {t:'bin',  op, l, r}   op: ∧ ∨ → ↔ =   binary connective / comparison
     {t:'quant',q, v, body} q: ∀ ∃ ι        quantifier / iota
   The 'aps' notation (S86) reads and prints the symbolic logic SL of
   Altshuler, Parsons & Schwarzschild 2019 over these same nodes; see the
   "SL" section below. The Lambda Calculator's reader (S91) reads the same
   nodes with that program's conventions; see "the Lambda Calculator reader".
   ========================================================================= */
(function () {
  'use strict';

  // ---- constructors -------------------------------------------------------
  const Sym  = (name) => ({ t: 'sym', name });
  const Lam  = (v, body, dom) => (dom ? { t: 'lam', v, body, dom } : { t: 'lam', v, body });
  const App  = (fn, arg) => ({ t: 'app', fn, arg });
  const Not  = (e) => ({ t: 'not', e });
  const Bin  = (op, l, r) => ({ t: 'bin', op, l, r });
  const Quant = (q, v, body) => ({ t: 'quant', q, v, body });
  const Partial = (e) => ({ t: 'partial', e });   // ∂(φ): partiality / presupposition operator (Ch.8 L∂)
  // S155: ∂(φ) ∧ ψ, as Coppock & Champollion write it, needs a formula ψ. A presupposed
  // individual, time or function has the colon in every notation (their §8.2.3).
  const colonDef = (d) => _disp === 'hk' || /^(sym|lam|gsum)$/.test(d.e.t) || (d.e.t === 'quant' && d.e.q === 'ι') || (d.e.t === 'bin' && d.e.op === '⊕');
  const Def  = (cond, e) => ({ t: 'def', cond, e }); // φ : ψ — value ψ defined iff condition φ (H&K partial functions, Ch.4/6)
  const Gsum = (e) => ({ t: 'gsum', e });         // ⊕π: generalized sum of a predicate ⟨σ,t⟩ → σ (Ch.10 theSUM)
  const Card = (e) => ({ t: 'card', e });         // |x|: cardinality — atoms of a sum, or satisfiers of a predicate → number n (Ch.10)

  // ---- tokenizer ----------------------------------------------------------
  // Operates on UNICODE input (callers convert ASCII shortcuts first).
  const BINDERS = { 'λ': 'lam', '∀': '∀', '∃': '∃', 'ι': 'ι' };

  // ---- the Lambda Calculator reader (S91) ----------------------------------
  // Files in the Lambda Calculator's plain-text exercise format, and answers
  // typed in a worksheet read from one, are read by that program's own
  // conventions (its wiki, "Exercise File Format" and "A Note on Operator
  // Precedence"). tryParse(src, mode, { syntax: 'lc', single }) sets _lc for
  // the one call; every other reading is unchanged. Under it:
  //   identifiers have several letters and stop at an unescaped capital A, E,
  //     I or L, which are binders; \A \E \I \L \V write the letters themselves;
  //     a binder's variable is a whole identifier (λQ, Lx', LV);
  //   x_e, X_<e,t> and k_'a give an identifier a type (tok.ty, kept on the node
  //     as Sym.ty and Lam/Quant.vt for type inference);
  //   brackets group and never delimit a quantifier's scope;
  //   f[a] and juxtaposition (X x) are application;
  //   {x | φ} is a set, read as its characteristic function;
  //   << <<< !<< >> >>> !>> ^^ VV != >= <= <: + are ⊆ ⊊ ⊄ ⊇ ⊋ ⊅ ∩ ∪ ≠ ≥ ≤ ≤ ⊕,
  //     ^ is ∧, and * between two operands is multiplication (·);
  //   \alpha … \Omega name Greek letters and \emptyset is ∅.
  // With `single` (the file's "single letter identifiers"), an identifier is
  // one letter with its primes, so Pabc is P(a,b,c).
  let _lc = null;
  const LC_GREEK = { alpha: 'α', beta: 'β', gamma: 'γ', delta: 'δ', epsilon: 'ε', zeta: 'ζ', eta: 'η', theta: 'θ',
    iota: 'ι', kappa: 'κ', lambda: 'λ', mu: 'μ', nu: 'ν', xi: 'ξ', omicron: 'ο', pi: 'π', rho: 'ρ', sigma: 'σ',
    tau: 'τ', upsilon: 'υ', phi: 'φ', chi: 'χ', psi: 'ψ', omega: 'ω', Gamma: 'Γ', Delta: 'Δ', Theta: 'Θ',
    Lambda: 'Λ', Xi: 'Ξ', Pi: 'Π', Sigma: 'Σ', Upsilon: 'Υ', Phi: 'Φ', Psi: 'Ψ', Omega: 'Ω', emptyset: '∅' };
  // \alpha → α in any text of a Lambda Calculator file (expressions, trees, directions)
  function lcGreek(str) { return String(str).replace(/\\([A-Za-z]+)/g, (m, n) => LC_GREEK[n] || m); }
  // An escaped capital (\A) is held as a private-use character until the
  // identifier that contains it is read, so no later rule takes it for a binder.
  const LC_ESC = 0xE000;
  const lcIsEsc = (c) => !!c && c.charCodeAt(0) > LC_ESC + 64 && c.charCodeAt(0) <= LC_ESC + 90;
  const lcUnesc = (s) => s.replace(/[\uE041-\uE05A]/g, (c) => String.fromCharCode(c.charCodeAt(0) - LC_ESC));
  function lcToUnicode(str) {
    let s = lcGreek(str);
    s = s.replace(/\\([A-Z])/g, (m, c) => String.fromCharCode(LC_ESC + c.charCodeAt(0)));
    // a type annotation (X_<e,<e,t>>) is set aside, so its >> is not read as ⊇
    const held = [];
    let out = '';
    for (let i = 0; i < s.length; i++) {
      if (s[i] === '_' && s[i + 1] === '<') {
        let d = 0, j = i + 1;
        for (; j < s.length; j++) { if (s[j] === '<') d++; else if (s[j] === '>' && --d === 0) break; }
        if (j < s.length) { held.push(s.slice(i, j + 1)); out += '\uF8FF' + (held.length - 1) + '\uF8FE'; i = j; continue; }
      }
      out += s[i];
    }
    return lcOps(out).replace(/\uF8FF(\d+)\uF8FE/g, (m, k) => held[+k]);
  }
  function lcOps(s) {
    return s.replace(/<->/g, '↔').replace(/->/g, '→')
      .replace(/!<</g, '⊄').replace(/<<</g, '⊊').replace(/<</g, '⊆')
      .replace(/!>>/g, '⊅').replace(/>>>/g, '⊋').replace(/>>/g, '⊇')
      .replace(/\^\^/g, '∩').replace(/\bVV\b/g, '∪')
      .replace(/!=/g, '≠').replace(/>=/g, '≥').replace(/<=/g, '≤').replace(/<:/g, '≤')
      .replace(/&/g, '∧').replace(/\^/g, '∧').replace(/~/g, '¬').replace(/\+/g, '⊕');
  }
  // Print a term so that the Lambda Calculator reader reads it back: a capital
  // A, E, I or L inside a longer identifier is escaped (HUGG\ING).
  function lcEscape(str) {
    return String(str).replace(/[A-Za-z0-9'’\-]+/g, (w) => (w.length > 1 ? w.replace(/[AEIL]/g, '\\$&') : w));
  }

  function tokenize(src) {
    const toks = [];
    let i = 0;
    // LC: a type annotation on an identifier (x_e, X_<e,t>, k_'a) at pos: its length, or 0
    const annLen = (pos) => {
      if (!_lc || src[pos] !== '_') return 0;
      const c1 = src[pos + 1] || '';
      if (c1 === '<' || c1 === '⟨') {
        let d = 0;
        for (let j = pos + 1; j < src.length; j++) {
          if (src[j] === '<' || src[j] === '⟨') d++;
          else if (src[j] === '>' || src[j] === '⟩') { d--; if (d === 0) return j + 1 - pos; }
        }
        return 0;
      }
      if (c1 === "'" && /[A-Za-z]/.test(src[pos + 2] || '')) return 3;
      if (/[a-z]/.test(c1) && !/[A-Za-z0-9_'’-]/.test(src[pos + 2] || '')) return 2;
      return 0;
    };
    const readAnn = () => {
      const n = annLen(i); if (!n) return null;
      const s = src.slice(i + 1, i + n); i += n;
      try { return lcCurry(parseType(s.replace(/⟨/g, '<').replace(/⟩/g, '>'))); } catch (e) { throw new ParseError('Unreadable type “' + s + '”'); }
    };
    // LC: an identifier from position i. `first` lets a binder's variable begin
    // with a capital binder letter (LV); later capitals A E I L end it.
    const lcStart = (c) => !!c && (/[A-Za-z]/.test(c) || lcIsEsc(c) || (/\p{L}/u.test(c) && !'λι'.includes(c)));
    const readLcIdent = () => {
      let j = i + 1;
      if (_lc.single) { while (j < src.length && /['’0-9]/.test(src[j])) j++; }
      else {
        while (j < src.length) {
          const c = src[j];
          if (c === '_') { if (annLen(j)) break; j++; continue; }
          if (/[AEIL]/.test(c)) break;
          if (/[A-Za-z0-9'’-]/.test(c) || lcIsEsc(c) || (/\p{L}/u.test(c) && !'λι'.includes(c))) { j++; continue; }
          break;
        }
      }
      const v = lcUnesc(src.slice(i, j)); i = j; return v;
    };
    // Binder letters in the Lambda-Calculator ASCII convention:
    //   L = λ, A = ∀, E = ∃, I = ι.  A binder is one of these uppercase
    //   letters immediately followed by a (single-letter) bound variable.
    const BINDER_ASCII = { L: 'λ', A: '∀', E: '∃', I: 'ι' };
    const readVar = () => {                 // single letter + digits/primes
      let j = i + 1;
      while (j < src.length && /[0-9_'’]/.test(src[j])) j++;
      const v = src.slice(i, j); i = j; return v;
    };
    while (i < src.length) {
      const c = src[i];
      if (/\s/.test(c)) { i++; continue; }
      if (_lc) {
        if (c === '{' || c === '}') { toks.push({ k: c }); i++; continue; }
        if (c === '⊑') { toks.push({ k: 'op', v: '≤' }); i++; continue; }   // the Lambda Calculator's ⊑ is parthood
        if (c === '·') { toks.push({ k: 'op', v: '·' }); i++; continue; }
        if (c === '∅') { toks.push({ k: 'id', v: '∅' }); i++; continue; }
        if ('λ∀∃ι'.includes(c) || ('LAEI'.includes(c) && lcStart(src[i + 1]))) {
          toks.push({ k: 'binder', v: { L: 'λ', A: '∀', E: '∃', I: 'ι' }[c] || c }); i++;
          while (i < src.length && /\s/.test(src[i])) i++;
          if (lcStart(src[i])) { const v = readLcIdent(); toks.push({ k: 'var', v, ty: readAnn() }); }
          continue;
        }
        if (lcStart(c)) { const v = readLcIdent(); toks.push({ k: 'id', v, ty: readAnn() }); continue; }
      }
      if (c === '-' && src[i + 1] === '>') { toks.push({ k: 'op', v: '→' }); i += 2; continue; }
      if (c === '<' && src[i + 1] === '-' && src[i + 2] === '>') { toks.push({ k: 'op', v: '↔' }); i += 3; continue; }
      // temporal-logic comparison operators (Chapter 12): precedence < / >, inclusion ⊆
      if (c === '<') { toks.push({ k: 'op', v: '<' }); i++; continue; }
      if (c === '>') { toks.push({ k: 'op', v: '>' }); i++; continue; }
      if (c === '⊆' || c === '⊑') { toks.push({ k: 'op', v: '⊆' }); i++; continue; }
      // S91: the Lambda Calculator's set relations and operations, and ≥
      if ('⊊⊄⊇⊋⊅∩∪≥'.includes(c)) { toks.push({ k: 'op', v: c }); i++; continue; }
      // mereology operators (Chapter 10): parthood ≤ (e×e→t), sum ⊕ (e×e→e)
      if (c === '≤') { toks.push({ k: 'op', v: '≤' }); i++; continue; }
      if (c === '⊕') { toks.push({ k: 'op', v: '⊕' }); i++; continue; }
      // plural star operator (Chapter 10): ∗P (⟨e,t⟩→⟨e,t⟩) — unary prefix
      if (c === '∗' || c === '*') { toks.push({ k: 'star' }); i++; continue; }
      // partiality / presupposition operator ∂ (Ch.8 L∂, Ch.12 tense): ∂(φ) is ⟨t,t⟩
      if (c === '∂') { toks.push({ k: 'partial' }); i++; continue; }
      // cardinality bars |x| (Chapter 10): balanced delimiters, parsed in operand position
      if (c === '|') { toks.push({ k: 'bar' }); i++; continue; }
      // cardinality function form #(x): tokenize # as an identifier (folded to a card node by the parser)
      if (c === '#') { toks.push({ k: 'id', v: '#' }); i++; continue; }
      // truth-value literals (Chapter 11 Quantifier Closure): verum ⊤ / falsum ⊥
      if (c === '⊤' || c === '⊥') { toks.push({ k: 'id', v: c }); i++; continue; }
      // numeric literals (Chapter 10 cardinality: card(x) = 2) — tokenized as id constants
      if (c >= '0' && c <= '9') { let j = i; while (j < src.length && src[j] >= '0' && src[j] <= '9') j++; toks.push({ k: 'id', v: src.slice(i, j) }); i = j; continue; }
      if ('λ∀∃ι'.includes(c)) {             // unicode binder + following var
        const map = { 'λ': 'λ', '∀': '∀', '∃': '∃', 'ι': 'ι' };
        toks.push({ k: 'binder', v: map[c] }); i++;
        while (i < src.length && /\s/.test(src[i])) i++;
        if (i < src.length && /[A-Za-z]/.test(src[i])) toks.push({ k: 'var', v: readVar() });
        continue;
      }
      if ('∧∨→↔='.includes(c)) { toks.push({ k: 'op', v: c }); i++; continue; }
      if (c === '&') { toks.push({ k: 'op', v: '∧' }); i++; continue; }
      if (c === '≠') { toks.push({ k: 'op', v: '≠' }); i++; continue; }
      if (c === '¬' || c === '~') { toks.push({ k: 'neg' }); i++; continue; }
      if (c === '(') { toks.push({ k: '(' }); i++; continue; }
      if (c === ')') { toks.push({ k: ')' }); i++; continue; }
      if (c === '[') { toks.push({ k: '[' }); i++; continue; }
      if (c === ']') { toks.push({ k: ']' }); i++; continue; }
      if (c === ',') { toks.push({ k: ',' }); i++; continue; }
      if (c === '.') { toks.push({ k: '.' }); i++; continue; }
      if (c === ':') { toks.push({ k: 'colon' }); i++; continue; }  // H&K partial-function definedness: λx : φ . ψ
      if (/[A-Za-z]/.test(c)) {
        // ASCII binder (L/A/E/I) — only when followed by a SINGLE-letter variable.
        // "Agent", "Every", "Legolas" stay as identifiers; "LxLe" = two binders.
        // Rule: treat as binder when the char after the variable is NOT a letter,
        // OR is itself a binder letter (so chained LxLe, AxEy, etc. work).
        if (BINDER_ASCII[c] && i + 1 < src.length && /[A-Za-z]/.test(src[i + 1])) {
          let jb = i + 2;
          while (jb < src.length && /[0-9_'']/.test(src[jb])) jb++;
          const nb = src[jb] || '';
          if (!/[A-Za-z]/.test(nb) || BINDER_ASCII[nb]) {
            toks.push({ k: 'binder', v: BINDER_ASCII[c] }); i++;
            toks.push({ k: 'var', v: readVar() });
            continue;
          }
        }
        // identifier: maximal run of letters/digits/prime/hyphen/underscore
        let j = i + 1;
        while (j < src.length && /[A-Za-z0-9_''-]/.test(src[j])) j++;
        toks.push({ k: 'id', v: src.slice(i, j) });
        i = j; continue;
      }
      throw new ParseError('Unexpected character “' + c + '”');
    }
    return toks;
  }

  // S101: the H&K notation prints the evaluation world w0 as plain w (symHTML,
  // toStr), so in that notation plain w is read back as w0. Bound worlds are
  // w', w'' and keep their names.
  const hkWorld = (name) => (_disp === 'hk' && name === 'w' ? 'w0' : name);
  // comparisons (one level) and the operators that bind tighter than them
  const CMP_OPS = ['=', '≠', '<', '>', '⊆', '≤', '≥', '⊊', '⊄', '⊇', '⊋', '⊅'];
  const TIGHT_OPS = ['⊕', '∩', '∪', '·'];
  function ParseError(msg) { this.message = msg; this.name = 'ParseError'; }
  ParseError.prototype = Object.create(Error.prototype);

  // ---- parser (recursive descent) ----------------------------------------
  // precedence (low→high): ↔ , → , ∨ , ∧ , (= ≠ < > ⊆) , ¬ , application , atom
  function parse(src) {
    // S86: in the 'aps' notation the reader is SL's (no ASCII binder letters,
    // restricted quantifiers, ⊓). Every other notation reads the core language.
    if (_disp === 'aps') return parseSL(src);
    return parseCore(src);
  }
  function parseCore(src) {
    const toks = tokenize(src);
    let p = 0;
    const peek = () => toks[p];
    const next = () => toks[p++];
    const expect = (k) => { if (!peek() || peek().k !== k) throw new ParseError('Expected ' + k); return next(); };

    function parseExpr() {
      const l = parseIff();
      // top-level H&K partiality: φ : ψ → Def(φ, ψ) — "ψ, defined iff φ". Lets a
      // partial-function answer key be authored in colon notation (it parses to a
      // Def, matches a derived Def, and displays as colon). The λ-internal colon is
      // consumed earlier in parseBinderChain, so this only fires at term top level.
      if (peek() && peek().k === 'colon') { next(); return Def(l, parseExpr()); }
      return l;
    }
    function parseIff() {
      let l = parseImp();
      while (peek() && peek().k === 'op' && peek().v === '↔') { next(); l = Bin('↔', l, parseImp()); }
      return l;
    }
    function parseImp() {
      let l = parseOr();
      if (peek() && peek().k === 'op' && peek().v === '→') { next(); return Bin('→', l, parseImp()); }
      return l;
    }
    function parseOr() {
      let l = parseAnd();
      while (peek() && ((peek().k === 'op' && peek().v === '∨') || (peek().k === 'id' && peek().v === 'V'))) {
        next(); l = Bin('∨', l, parseAnd());
      }
      return l;
    }
    function parseAnd() {
      let l = parseCmp();
      while (peek() && peek().k === 'op' && peek().v === '∧') { next(); l = Bin('∧', l, parseCmp()); }
      return l;
    }
    function parseCmp() {
      let l = parseOplus();
      if (peek() && peek().k === 'op' && CMP_OPS.includes(peek().v)) {
        const op = next().v; return Bin(op, l, parseOplus());
      }
      return l;
    }
    // ⊕ (mereological sum, Ch.10) — left-associative so f⊕s⊕n works. S91: the
    // set operations ∩ ∪ and (Lambda Calculator files) multiplication, written *
    // between two operands, sit at the same level, above the comparisons.
    function parseOplus() {
      let l = parseNeg();
      while (peek() && ((peek().k === 'op' && TIGHT_OPS.includes(peek().v)) || (_lc && peek().k === 'star'))) {
        const t = next(); l = Bin(t.k === 'star' ? '·' : t.v, l, parseNeg());
      }
      return l;
    }
    function parseNeg() {
      if (peek() && peek().k === 'neg') { next(); return Not(parseNeg()); }
      return parseApp();
    }
    // LC: an operand that can follow a function with no bracket (X x, P a b)
    const jux = (t) => !!t && (t.k === 'var' || t.k === '{' || (t.k === 'id' && t.v !== 'V'));
    function parseApp() {
      let head = parseAtom();
      // trailing applications: f(a)(b), [..](a); LC also f[a] and X x
      while (peek() && (peek().k === '(' || (_lc && (peek().k === '[' || jux(peek()))))) {
        if (_lc && jux(peek())) { head = App(head, parseAtom()); continue; }
        const close = next().k === '(' ? ')' : ']';
        const args = [parseExpr()];
        while (peek() && peek().k === ',') { next(); args.push(parseExpr()); }
        expect(close);
        for (const a of args) head = App(head, a);
      }
      return head;
    }
    function parseBinderChain() {
      const b = next(); // binder token
      if (!peek() || peek().k !== 'var') throw new ParseError('Expected variable after binder');
      const vtok = next(); const v = hkWorld(vtok.v);
      // H&K partial function: λx : φ . ψ — a definedness condition after the colon
      let dom = null;
      if (b.v === 'λ' && peek() && peek().k === 'colon') { next(); dom = parseExpr(); }
      // chain another binder, or read body
      let body;
      if (peek() && peek().k === 'binder') body = parseBinderChain();
      else if (b.v !== 'λ' && !_lc && peek() && peek().k === '[') {
        // Scope-delimiting bracket: ∀x[φ], ∃y[φ], ιz[φ] — the quantifier's scope
        // is exactly the bracketed expression (standard textbook notation), so a
        // following operator (∧, →, …) attaches OUTSIDE the quantifier.
        body = parseAtom();
      }
      else { if (peek() && peek().k === '.') next(); body = parseExpr(); }
      const bound = b.v === 'λ' ? Lam(v, body, dom) : Quant(b.v, v, body);
      if (vtok.ty) bound.vt = vtok.ty;          // LC: Lx_e — the variable's declared type
      return bound;
    }
    function parseAtom() {
      const t = peek();
      if (!t) throw new ParseError('Unexpected end of expression');
      if (t.k === 'binder') return parseBinderChain();
      if (t.k === 'neg') return parseNeg();
      // |x| — cardinality bars (Ch.10): consume open bar, parse inner, expect close bar
      if (t.k === 'bar') { next(); const inner = parseExpr(); expect('bar'); return Card(inner); }
      // ∗P — consume star then grab the next atom; parseApp then applies (x) correctly
      if (t.k === 'star') { next(); return { t: 'star', e: parseAtom() }; }
      // ∂(φ) — presupposition operator; always written with explicit parens, so parseAtom grabs the group
      if (t.k === 'partial') { next(); return Partial(parseAtom()); }
      // ⊕π / >π — generalized sum (prefix position only): the binary uses of ⊕ and >
      // are consumed by parseOplus/parseCmp AFTER an operand, so a ⊕ or > seen here
      // (operand position) is unambiguously the generalized-sum prefix.
      if (t.k === 'op' && (t.v === '⊕' || t.v === '>')) { next(); return Gsum(parseAtom()); }
      if (t.k === '(') { next(); const e = parseExpr(); expect(')'); return e; }
      if (t.k === '[') { next(); const e = parseExpr(); expect(']'); return e; }
      // LC: {x | φ}, the set of x such that φ, read as its characteristic function
      if (t.k === '{') {
        next(); const vt = next();
        if (!vt || (vt.k !== 'id' && vt.k !== 'var')) throw new ParseError('Expected a variable after {');
        expect('bar'); const body = parseExpr(); expect('}');
        const set = Lam(vt.v, body); if (vt.ty) set.vt = vt.ty; return set;
      }
      if (t.k === 'id') {
        // |·| written function-style: card(e) or #(e) → cardinality node
        // (not in Lambda Calculator files, where card is a constant like any other)
        if (!_lc && (t.v === 'card' || t.v === '#') && toks[p + 1] && toks[p + 1].k === '(') {
          next(); next(); const inner = parseExpr(); expect(')'); return Card(inner);
        }
        next(); const sym = Sym(hkWorld(t.v)); if (t.ty) sym.ty = t.ty; return sym;
      }
      throw new ParseError('Unexpected token');
    }

    const e = parseExpr();
    if (p < toks.length) throw new ParseError('Unexpected trailing input');
    return e;
  }

  // ---- free variables & substitution -------------------------------------
  function freeVars(e, acc = new Set(), bound = new Set()) {
    switch (e.t) {
      case 'sym': if (!bound.has(e.name)) acc.add(e.name); break;
      case 'lam': { const b2 = new Set(bound); b2.add(e.v); if (e.dom) freeVars(e.dom, acc, b2); freeVars(e.body, acc, b2); break; }
      case 'quant': { const b2 = new Set(bound); b2.add(e.v); freeVars(e.body, acc, b2); break; }
      case 'app': freeVars(e.fn, acc, bound); freeVars(e.arg, acc, bound); break;
      case 'not': freeVars(e.e, acc, bound); break;
      case 'def': freeVars(e.cond, acc, bound); freeVars(e.e, acc, bound); break;
      case 'star': freeVars(e.e, acc, bound); break;
      case 'partial': freeVars(e.e, acc, bound); break;
      case 'gsum': freeVars(e.e, acc, bound); break;
      case 'card': freeVars(e.e, acc, bound); break;
      case 'bin': freeVars(e.l, acc, bound); freeVars(e.r, acc, bound); break;
    }
    return acc;
  }

  // preferred alternates when a name collides: x→y→z→u→v→w, then subscripts
  const VAR_ALTERNATES = { x: ['y','z','u','v','w'], y: ['z','u','v','w'], z: ['u','v','w'], e: ['d','s'], P: ['Q','R'], Q: ['R','S'] };
  function freshName(base, avoid) {
    let n = base.replace(/[0-9']+$/, '');
    // S148: a world that has to be renamed takes another prime. The H&K notation
    // prints the world of evaluation as w, so a bound w beside it would be read
    // as that, and w1, w2 are the variables of the indices.
    if (n === 'w') for (const p of ["'", "''", "'''", "''''", "'''''"]) if (!avoid.has(n + p)) return n + p;
    if (!avoid.has(n)) return n;
    // try harmless single-letter alternates first (y, z, … before x1)
    const alts = VAR_ALTERNATES[n] || [];
    for (const a of alts) if (!avoid.has(a)) return a;
    // fall back to numeric subscripts
    let cand = n, k = 0;
    while (avoid.has(cand)) { k++; cand = n + k; }
    return cand;
  }

  // S114: a node may carry an origin mark `o` (links.js: the word it came from).
  // The rewriting functions below build new nodes, and each hands the mark on
  // through here. A term without marks, which is every term outside links.js,
  // passes through untouched.
  const keepO = (r, e) => (e && e.o !== undefined && r && typeof r === 'object' && r.o === undefined ? Object.assign({}, r, { o: e.o }) : r);
  // substitute value for free occurrences of varName in e (capture-avoiding)
  function subst(e, varName, value) { return keepO(substRaw(e, varName, value), e); }
  function substRaw(e, varName, value) {
    switch (e.t) {
      case 'sym': return e.name === varName ? value : e;
      case 'app': return App(subst(e.fn, varName, value), subst(e.arg, varName, value));
      case 'not': return Not(subst(e.e, varName, value));
      case 'def': return Def(subst(e.cond, varName, value), subst(e.e, varName, value));
      case 'star': return { t: 'star', e: subst(e.e, varName, value) };
      case 'partial': return Partial(subst(e.e, varName, value));
      case 'gsum': return Gsum(subst(e.e, varName, value));
      case 'card': return Card(subst(e.e, varName, value));
      case 'bin': return Bin(e.op, subst(e.l, varName, value), subst(e.r, varName, value));
      case 'lam':
      case 'quant': {
        if (e.v === varName) return e; // shadowed
        const fvVal = freeVars(value);
        let v = e.v, body = e.body, dom = e.dom;
        if (fvVal.has(v)) { // would capture → rename
          const avoid = new Set([...fvVal, ...freeVars(body), varName]);
          if (dom) for (const n of freeVars(dom)) avoid.add(n);
          const nv = freshName(v, avoid);
          body = subst(body, v, Sym(nv));
          if (dom) dom = subst(dom, v, Sym(nv));
          v = nv;
        }
        const nb = subst(body, varName, value);
        if (e.t === 'lam') return Lam(v, nb, dom ? subst(dom, varName, value) : undefined);
        return Quant(e.q, v, nb);
      }
    }
    return e;
  }

  // ---- beta reduction -----------------------------------------------------
  function findRedex(e) { // leftmost-outermost; returns path or null
    if (e.t === 'app' && e.fn.t === 'lam') return [];
    const recurse = (child, key) => { const r = findRedex(child); return r ? [key, ...r] : null; };
    switch (e.t) {
      case 'app': return recurse(e.fn, 'fn') || recurse(e.arg, 'arg');
      case 'lam': return (e.dom && recurse(e.dom, 'dom')) || recurse(e.body, 'body');
      case 'def': return recurse(e.cond, 'cond') || recurse(e.e, 'e');
      case 'quant': return recurse(e.body, 'body');
      case 'not': return recurse(e.e, 'e');
      case 'star': return recurse(e.e, 'e');
      case 'partial': return recurse(e.e, 'e');
      case 'gsum': return recurse(e.e, 'e');
      case 'card': return recurse(e.e, 'e');
      case 'bin': return recurse(e.l, 'l') || recurse(e.r, 'r');
    }
    return null;
  }
  function reduceAt(e, path) {
    if (path.length === 0) {
      // e is App(Lam(v,body[,dom]), arg) — a partial λ discharges its definedness
      // condition into a Def node wrapping the reduced body.
      const lam = e.fn, arg = e.arg;
      const reduced = subst(lam.body, lam.v, arg);
      return lam.dom ? Def(subst(lam.dom, lam.v, arg), reduced) : reduced;
    }
    const [k, ...rest] = path;
    const clone = Object.assign({}, e);
    clone[k] = reduceAt(e[k], rest);
    return clone;
  }
  function betaStep(e) { const p = findRedex(e); return p ? reduceAt(e, p) : null; }
  // S91 (lambda-conversion exercises): every redex, as paths in leftmost-outermost order
  function redexPaths(e, at = [], out = []) {
    if (!e || typeof e !== 'object') return out;
    if (e.t === 'app' && e.fn.t === 'lam') out.push(at);
    for (const k of ['fn', 'arg', 'dom', 'body', 'cond', 'e', 'l', 'r']) if (e[k] && typeof e[k] === 'object') redexPaths(e[k], at.concat(k), out);
    return out;
  }
  const nodeAt = (e, path) => path.reduce((n, k) => n[k], e);
  // Would converting the redex (λv.body)(arg) capture a free variable of arg?
  // That is, does a binder in body that binds a free variable of arg have a
  // free occurrence of v in its scope? The reducer renames such a binder by
  // itself; the Lambda Calculator asks for the alphabetic variant first.
  // The redex at path with every binder that would capture renamed: the
  // alphabetic variant the Lambda Calculator asks for before the conversion.
  function alphaVariantAt(e, path) {
    const redex = nodeAt(e, path), lam = redex.fn, fvArg = freeVars(redex.arg);
    const names = new Set([...fvArg, ...freeVars(lam.body), lam.v]);
    (function collect(n) { if (!n || typeof n !== 'object') return; if (n.v) names.add(n.v); for (const k of ['fn', 'arg', 'dom', 'body', 'cond', 'e', 'l', 'r']) collect(n[k]); })(lam.body);
    function walk(n) {
      if (!n || typeof n !== 'object') return n;
      if (n.t === 'lam' || n.t === 'quant') {
        if (n.v === lam.v) return n;
        let v = n.v, body = n.body, dom = n.dom;
        if (fvArg.has(v) && (freeVars(body).has(lam.v) || (dom && freeVars(dom).has(lam.v)))) {
          const nv = freshName(v, names); names.add(nv);
          body = subst(body, v, Sym(nv)); if (dom) dom = subst(dom, v, Sym(nv)); v = nv;
        }
        body = walk(body); if (dom) dom = walk(dom);
        return n.t === 'lam' ? Lam(v, body, dom) : Quant(n.q, v, body);
      }
      const c = Object.assign({}, n);
      for (const k of ['fn', 'arg', 'cond', 'e', 'l', 'r']) if (c[k] && typeof c[k] === 'object') c[k] = walk(c[k]);
      return c;
    }
    const variant = App(Lam(lam.v, walk(lam.body), lam.dom ? walk(lam.dom) : undefined), redex.arg);
    const put = (n, p) => { if (!p.length) return variant; const c = Object.assign({}, n); c[p[0]] = put(n[p[0]], p.slice(1)); return c; };
    return put(e, path);
  }
  function betaCaptures(redex) {
    const lam = redex.fn, fvArg = freeVars(redex.arg);
    function walk(n) {
      if (!n || typeof n !== 'object') return false;
      if (n.t === 'lam' || n.t === 'quant') {
        if (n.v === lam.v) return false;                       // v is shadowed below here
        if (fvArg.has(n.v) && (freeVars(n.body).has(lam.v) || (n.dom && freeVars(n.dom).has(lam.v)))) return true;
        return walk(n.dom) || walk(n.body);
      }
      for (const k of ['fn', 'arg', 'cond', 'e', 'l', 'r']) if (n[k] && walk(n[k])) return true;
      return false;
    }
    return walk(lam.body) || (lam.dom ? walk(lam.dom) : false);
  }
  // ---- boolean identity laws (Chapter 11): φ∧⊤≡φ, φ∨⊥≡φ, φ∧⊥≡⊥, … --------
  // Applied after β-normalisation so a Quantifier-Closure result like
  // ∃e[bark(e) ∧ agent(e,s) ∧ ⊤] collapses to ∃e[bark(e) ∧ agent(e,s)].
  // Pure simplification (never introduces a β-redex), so it is sound to run
  // once, bottom-up, at the end of normalize.
  function simplifyBool(e) { return keepO(simplifyBoolRaw(e), e); }
  function simplifyBoolRaw(e) {
    if (!e || typeof e !== 'object') return e;
    const T = (x) => x && x.t === 'sym' && x.name === '⊤';
    const F = (x) => x && x.t === 'sym' && x.name === '⊥';
    switch (e.t) {
      case 'bin': {
        const l = simplifyBool(e.l), r = simplifyBool(e.r);
        if (e.op === '∧') { if (T(l)) return r; if (T(r)) return l; if (F(l) || F(r)) return Sym('⊥'); }
        else if (e.op === '∨') { if (F(l)) return r; if (F(r)) return l; if (T(l) || T(r)) return Sym('⊤'); }
        else if (e.op === '→') { if (T(l)) return r; if (F(l)) return Sym('⊤'); if (T(r)) return Sym('⊤'); }
        return Bin(e.op, l, r);
      }
      case 'not': {
        const x = simplifyBool(e.e);
        if (T(x)) return Sym('⊥');
        if (F(x)) return Sym('⊤');
        return Not(x);
      }
      case 'app': return App(simplifyBool(e.fn), simplifyBool(e.arg));
      case 'lam': return Lam(e.v, simplifyBool(e.body), e.dom ? simplifyBool(e.dom) : undefined);
      case 'quant': return Quant(e.q, e.v, simplifyBool(e.body));
      case 'def': return Def(simplifyBool(e.cond), simplifyBool(e.e));
      case 'star': return { t: 'star', e: simplifyBool(e.e) };
      case 'partial': return { t: 'partial', e: simplifyBool(e.e) };   // ∂ is opaque: descend but never eliminate
      case 'gsum': return { t: 'gsum', e: simplifyBool(e.e) };
      case 'card': return { t: 'card', e: simplifyBool(e.e) };
      default: return e;
    }
  }
  // ---- mereological sum laws (Chapter 10): ⊕ is associative, commutative,
  // idempotent (ACI). Flatten nested sums and drop duplicate parts so f⊕f≡f and
  // f⊕s⊕f≡f⊕s at the level of display; commutativity across two distinct sums is
  // handled in alphaEqualAC. Source order is preserved (no sort) so a derived sum
  // reads in the order it was composed.
  function flattenOplus(e) { return (e && e.t === 'bin' && e.op === '⊕') ? [...flattenOplus(e.l), ...flattenOplus(e.r)] : [e]; }
  function simplifyOplus(e) { return keepO(simplifyOplusRaw(e), e); }
  function simplifyOplusRaw(e) {
    if (!e || typeof e !== 'object') return e;
    switch (e.t) {
      case 'bin': {
        const l = simplifyOplus(e.l), r = simplifyOplus(e.r);
        if (e.op === '⊕') {
          const parts = [...flattenOplus(l), ...flattenOplus(r)];
          const uniq = [];
          for (const p of parts) if (!uniq.some((q) => alphaEqual(p, q))) uniq.push(p);
          return uniq.reduce((acc, x) => (acc ? Bin('⊕', acc, x) : x));
        }
        return Bin(e.op, l, r);
      }
      case 'not': return Not(simplifyOplus(e.e));
      case 'app': return App(simplifyOplus(e.fn), simplifyOplus(e.arg));
      case 'lam': return Lam(e.v, simplifyOplus(e.body), e.dom ? simplifyOplus(e.dom) : undefined);
      case 'quant': return Quant(e.q, e.v, simplifyOplus(e.body));
      case 'def': return Def(simplifyOplus(e.cond), simplifyOplus(e.e));
      case 'star': return { t: 'star', e: simplifyOplus(e.e) };
      case 'partial': return Partial(simplifyOplus(e.e));
      case 'gsum': return Gsum(simplifyOplus(e.e));
      case 'card': return Card(simplifyOplus(e.e));
      default: return e;
    }
  }
  // ---- partiality projection: float Def(φ,ψ) toward the root (Ch.4/6) -------
  // A partial-function application β-reduces to a Def node; this pass bubbles the
  // definedness condition up through application, connectives, etc., conjoining
  // conditions — mirroring how simplifyOplus flattens ⊕. It is projection-LITE: a
  // condition cannot escape a binder of one of its free variables (kept inside).
  // Treated opaquely, like ∂: carried and merged, never decided.
  function floatDef(e) { return keepO(floatDefRaw(e), e); }
  function floatDefRaw(e) {
    if (!e || typeof e !== 'object') return e;
    switch (e.t) {
      case 'def': {
        const cond = floatDef(e.cond), inner = floatDef(e.e);
        if (inner.t === 'def') return Def(Bin('∧', cond, inner.cond), inner.e);
        return Def(cond, inner);
      }
      case 'app': {
        const fn = floatDef(e.fn), arg = floatDef(e.arg);
        const fd = fn.t === 'def', ad = arg.t === 'def';
        if (fd || ad) {
          const cond = fd && ad ? Bin('∧', fn.cond, arg.cond) : (fd ? fn.cond : arg.cond);
          return Def(cond, App(fd ? fn.e : fn, ad ? arg.e : arg));
        }
        return App(fn, arg);
      }
      case 'bin': {
        const l = floatDef(e.l), r = floatDef(e.r);
        const ld = l.t === 'def', rd = r.t === 'def';
        if (ld || rd) {
          const cond = ld && rd ? Bin('∧', l.cond, r.cond) : (ld ? l.cond : r.cond);
          return Def(cond, Bin(e.op, ld ? l.e : l, rd ? r.e : r));
        }
        return Bin(e.op, l, r);
      }
      case 'not': { const x = floatDef(e.e); return x.t === 'def' ? Def(x.cond, Not(x.e)) : Not(x); }
      case 'star': { const x = floatDef(e.e); return x.t === 'def' ? Def(x.cond, { t: 'star', e: x.e }) : { t: 'star', e: x }; }
      case 'partial': { const x = floatDef(e.e); return x.t === 'def' ? Def(x.cond, Partial(x.e)) : Partial(x); }
      case 'gsum': { const x = floatDef(e.e); return x.t === 'def' ? Def(x.cond, Gsum(x.e)) : Gsum(x); }
      case 'card': { const x = floatDef(e.e); return x.t === 'def' ? Def(x.cond, Card(x.e)) : Card(x); }
      case 'lam': {
        const body = floatDef(e.body), dom = e.dom ? floatDef(e.dom) : undefined;
        if (body.t === 'def' && !freeVars(body.cond).has(e.v)) return Def(body.cond, Lam(e.v, body.e, dom));
        return Lam(e.v, body, dom);
      }
      case 'quant': {
        const body = floatDef(e.body);
        if (body.t === 'def' && !freeVars(body.cond).has(e.v)) return Def(body.cond, Quant(e.q, e.v, body.e));
        return Quant(e.q, e.v, body);
      }
      default: return e;
    }
  }
  // normalizeInfo: like normalize, but reports whether the term actually reached
  // a normal form. complete:false means a step cap tripped (runaway term) and
  // the returned term is only PARTIALLY reduced — callers must treat it as an
  // error state and never grade against it (W13e). Control flow is identical
  // to the historical normalize(), so `term` is byte-for-byte what normalize
  // always returned.
  // S147: the one-point laws can put a function where a variable was applied
  // (∀p[p = λw.φ → p(w')] is (λw.φ)(w')), so what they leave is reduced again.
  function normalizeInfo(e, max = 1000) {
    let r = normalizeOnce(e, max);
    for (let k = 0; k < 20 && r.complete && betaStep(r.term); k++) r = normalizeOnce(r.term, max);
    return r;
  }
  function normalizeOnce(e, max) {
    let cur = e, guard = 0, complete = false;
    // Interleave β-reduction with Def-floating: floating Def out of an application
    // can expose a fresh redex (App(Def(φ,f),a) → Def(φ,App(f,a))), so loop until stable.
    while (guard++ < max) {
      let n = 0, betaCapped = true;
      while (n++ < max) { const s = betaStep(cur); if (!s) { betaCapped = false; break; } cur = s; }
      const lifted = floatDef(cur);
      if (alphaEqual(lifted, cur)) { cur = lifted; if (!betaCapped) complete = true; break; }
      cur = lifted;
    }
    return { term: floatDef(simplifyEq(simplifyOplus(simplifyBool(cur)))), complete };
  }
  function normalize(e, max = 1000) { return normalizeInfo(e, max).term; }
  // ---- one-point / equality-elimination laws (Partee 1986 type-shifting) ---
  // Sound logical equivalences that the type-shifters BE and lower rely on to
  // produce reduced forms:
  //   ∃x[(x=a) ∧ φ] ≡ φ[a/x]     (and a=x, equality anywhere in the ∧)
  //   ιx.(x=a)      ≡ a
  //   ∀x[(x=a) → φ] ≡ φ[a/x]
  // Guard: a must not contain x (checked via freeVars). Run bottom-up in
  // normalize after the other simplifiers; applied to derived AND target, so
  // answer-matching stays consistent.
  function flattenAnd(e) { return (e && e.t === 'bin' && e.op === '∧') ? [...flattenAnd(e.l), ...flattenAnd(e.r)] : [e]; }
  // If `node` is an equality binding the variable `v` to a v-free term, return
  // that term (the "a" in x=a / a=x); else null.
  function eqWitness(node, v) {
    if (!node || node.t !== 'bin' || node.op !== '=') return null;
    const l = node.l, r = node.r;
    if (l.t === 'sym' && l.name === v && !freeVars(r).has(v)) return r;
    if (r.t === 'sym' && r.name === v && !freeVars(l).has(v)) return l;
    return null;
  }
  function simplifyEq(e) { return keepO(simplifyEqRaw(e), e); }
  function simplifyEqRaw(e) {
    if (!e || typeof e !== 'object') return e;
    switch (e.t) {
      case 'quant': {
        const body = simplifyEq(e.body), v = e.v;
        if (e.q === 'ι') {                       // ιx.(x=a) → a
          const a = eqWitness(body, v);
          if (a) return a;
          return Quant('ι', v, body);
        }
        if (e.q === '∃') {                       // ∃x[ … ∧ (x=a) ∧ … ] → (…)[a/x]
          const conj = flattenAnd(body);
          let a = null, idx = -1;
          for (let i = 0; i < conj.length; i++) { const w = eqWitness(conj[i], v); if (w) { a = w; idx = i; break; } }
          if (a) {
            const rest = conj.filter((_, i) => i !== idx).map((c) => subst(c, v, a));
            if (rest.length === 0) return Sym('⊤');
            return simplifyEq(rest.reduce((acc, x) => Bin('∧', acc, x)));
          }
          return Quant('∃', v, body);
        }
        if (e.q === '∀') {                       // ∀x[(x=a) → φ] → φ[a/x]
          if (body.t === 'bin' && body.op === '→') {
            const a = eqWitness(body.l, v);
            if (a) return simplifyEq(subst(body.r, v, a));
          }
          return Quant('∀', v, body);
        }
        return Quant(e.q, v, body);
      }
      case 'bin': return Bin(e.op, simplifyEq(e.l), simplifyEq(e.r));
      case 'not': return Not(simplifyEq(e.e));
      case 'app': return App(simplifyEq(e.fn), simplifyEq(e.arg));
      case 'lam': return Lam(e.v, simplifyEq(e.body), e.dom ? simplifyEq(e.dom) : undefined);
      case 'star': return { t: 'star', e: simplifyEq(e.e) };
      case 'partial': return Partial(simplifyEq(e.e));
      case 'def': return Def(simplifyEq(e.cond), simplifyEq(e.e));
      case 'gsum': return Gsum(simplifyEq(e.e));
      case 'card': return Card(simplifyEq(e.e));
      default: return e;
    }
  }
  function isNormal(e) { return findRedex(e) === null; }

  // ---- eta reduction: λx.(f x) → f  when x ∉ FV(f) -----------------------
  function etaReduce(e) {
    switch (e.t) {
      case 'lam': {
        const body = etaReduce(e.body);
        if (!e.dom && body.t === 'app' && body.arg.t === 'sym' && body.arg.name === e.v) {
          const fv = freeVars(body.fn);
          const xFree = fv.has ? fv.has(e.v) : fv.includes(e.v);
          if (!xFree) return etaReduce(body.fn);
        }
        return e.dom ? { t: 'lam', v: e.v, body, dom: etaReduce(e.dom) } : { t: 'lam', v: e.v, body };
      }
      case 'def': return Def(etaReduce(e.cond), etaReduce(e.e));
      case 'app': return { t: 'app', fn: etaReduce(e.fn), arg: etaReduce(e.arg) };
      case 'not': return { t: 'not', e: etaReduce(e.e) };
      case 'star': return { t: 'star', e: etaReduce(e.e) };
      case 'partial': return { t: 'partial', e: etaReduce(e.e) };
      case 'gsum': return { t: 'gsum', e: etaReduce(e.e) };
      case 'card': return { t: 'card', e: etaReduce(e.e) };
      case 'bin': return { t: 'bin', op: e.op, l: etaReduce(e.l), r: etaReduce(e.r) };
      case 'quant': return { t: 'quant', q: e.q, v: e.v, body: etaReduce(e.body) };
      default: return e;
    }
  }
  // Compare two terms up to αβη + AC (used for lenient answer checking)
  function equivACη(a, b) {
    // S86: SL's quantifier symbols and ⊓ are unfolded here and nowhere else, so
    // an SL term is compared by meaning with any other term (slUnfold returns
    // its argument untouched when the term has no SL construct).
    try { return alphaEqualAC(etaReduce(normalize(slUnfold(a))), etaReduce(normalize(slUnfold(b)))); }
    catch { return false; }
  }

  // ---- alpha equivalence --------------------------------------------------
  function alphaEqual(a, b, env = []) {
    if (a.t !== b.t) return false;
    switch (a.t) {
      case 'sym': return sameVar(a.name, b.name, env);
      case 'app': return alphaEqual(a.fn, b.fn, env) && alphaEqual(a.arg, b.arg, env);
      case 'not': return alphaEqual(a.e, b.e, env);
      case 'star': return alphaEqual(a.e, b.e, env);
      case 'partial': return alphaEqual(a.e, b.e, env);
      case 'def': return alphaEqual(a.cond, b.cond, env) && alphaEqual(a.e, b.e, env);
      case 'gsum': return alphaEqual(a.e, b.e, env);
      case 'card': return alphaEqual(a.e, b.e, env);
      case 'bin': return a.op === b.op && alphaEqual(a.l, b.l, env) && alphaEqual(a.r, b.r, env);
      case 'lam': {
        if (!!a.dom !== !!b.dom) return false;
        const e2 = env.concat([[a.v, b.v]]);
        if (a.dom && !alphaEqual(a.dom, b.dom, e2)) return false;
        return alphaEqual(a.body, b.body, e2);
      }
      case 'quant': {
        if (a.q !== b.q) return false;
        const e2 = env.concat([[a.v, b.v]]); return alphaEqual(a.body, b.body, e2);
      }
    }
    return false;
  }
  // The binders passed on the way down, outermost first, as [name in a, name in
  // b]. Two names stand for the same variable when the nearest binder of each is
  // the same pair, or when neither is bound and the names agree (S115: read from
  // a's side alone, λx.f(x, ιy.g(x)) passed for λx.f(x, ιx.g(x)), since x led to
  // x whichever of b's two binders was meant).
  function sameVar(x, y, env) {
    for (let i = env.length - 1; i >= 0; i--) {
      const inA = env[i][0] === x, inB = env[i][1] === y;
      if (inA || inB) return inA && inB;
    }
    return x === y;
  }

  // like alphaEqual, but ∧ and ∨ are treated as commutative at every depth
  // (so a student's Predicate Modification answer is accepted in either order)
  function alphaEqualAC(a, b, env = []) {
    // H&K partial functions: Def(φ,ψ) ≡ ∂(φ) ∧ ψ for ANSWER-MATCHING only — a
    // colon-style (H&K) derivation validates against a ∂-style (C&C) target and
    // vice versa. Display is governed separately by notation mode; this rewrite
    // never changes what is rendered.
    if ((a.t === 'def') !== (b.t === 'def')) {
      const d = a.t === 'def' ? a : b, o = a.t === 'def' ? b : a;
      return alphaEqualAC(Bin('∧', Partial(d.cond), d.e), o, env);
    }
    if (a.t !== b.t) return false;
    switch (a.t) {
      case 'sym': return sameVar(a.name, b.name, env);
      case 'app': return alphaEqualAC(a.fn, b.fn, env) && alphaEqualAC(a.arg, b.arg, env);
      case 'not': return alphaEqualAC(a.e, b.e, env);
      case 'star': return alphaEqualAC(a.e, b.e, env);
      case 'partial': return alphaEqualAC(a.e, b.e, env);
      case 'def': return alphaEqualAC(a.cond, b.cond, env) && alphaEqualAC(a.e, b.e, env);
      case 'gsum': return alphaEqualAC(a.e, b.e, env);
      case 'card': return alphaEqualAC(a.e, b.e, env);
      case 'bin': {
        if (a.op !== b.op) return false;
        // For AC(I) operators, flatten into multisets and compare. ∧/∨ are AC;
        // ⊕ (mereological sum) is additionally idempotent, but normalize() has
        // already dropped duplicate parts, so multiset matching is exact here.
        if (a.op === '∧' || a.op === '∨' || a.op === '⊕') {
          function flatBin(node, op) {
            if (node.t === 'bin' && node.op === op) return [...flatBin(node.l, op), ...flatBin(node.r, op)];
            return [node];
          }
          const la = flatBin(a, a.op), lb = flatBin(b, b.op);
          if (la.length !== lb.length) return false;
          const used = new Array(lb.length).fill(false);
          for (const ea of la) {
            let found = false;
            for (let i = 0; i < lb.length; i++) {
              if (!used[i] && alphaEqualAC(ea, lb[i], env)) { used[i] = true; found = true; break; }
            }
            if (!found) return false;
          }
          return true;
        }
        // = and ≠ are commutative (symmetric): a=b ≡ b=a. Match the {l,r} pair unordered.
        if (a.op === '=' || a.op === '≠') {
          return (alphaEqualAC(a.l, b.l, env) && alphaEqualAC(a.r, b.r, env)) ||
                 (alphaEqualAC(a.l, b.r, env) && alphaEqualAC(a.r, b.l, env));
        }
        return alphaEqualAC(a.l, b.l, env) && alphaEqualAC(a.r, b.r, env);
      }
      case 'lam': { if (!!a.dom !== !!b.dom) return false; const e2 = env.concat([[a.v, b.v]]); if (a.dom && !alphaEqualAC(a.dom, b.dom, e2)) return false; return alphaEqualAC(a.body, b.body, e2); }
      case 'quant': { if (a.q !== b.q) return false; const e2 = env.concat([[a.v, b.v]]); return alphaEqualAC(a.body, b.body, e2); }
    }
    return false;
  }

  // compare two source strings for meaning-equality (parse + normalize + alpha)
  function equiv(srcA, srcB) {
    try {
      const a = normalize(parse(srcA));
      const b = normalize(parse(srcB));
      // also allow commutativity of ∧ ∨ at top level for friendliness
      return alphaEqual(a, b) || alphaEqualMod(a, b);
    } catch (e) { return false; }
  }
  // allow commutativity of ∧/∨ (one level, recursive)
  function alphaEqualMod(a, b, env = []) {
    if (a.t === 'bin' && b.t === 'bin' && a.op === b.op && (a.op === '∧' || a.op === '∨')) {
      if (alphaEqual(a.l, b.l, env) && alphaEqual(a.r, b.r, env)) return true;
      if (alphaEqual(a.l, b.r, env) && alphaEqual(a.r, b.l, env)) return true;
    }
    return false;
  }

  // ---- types --------------------------------------------------------------
  // Type repr: string atom ('e','t',...) | {from,to} | {prod:[t1,t2]} | {var:'a'}
  function parseType(src) {
    let i = 0;
    function ws() { while (i < src.length && /\s/.test(src[i])) i++; }
    function atom() {
      ws();
      const c = src[i];
      if (c === '<' || c === '⟨') {
        i++; const left = type(); ws();
        if (src[i] === '>' || src[i] === '⟩') { i++; return left; } // ⟨et⟩ shorthand = grouping
        if (src[i] === ',') i++;
        const right = type(); ws();
        if (src[i] === '>' || src[i] === '⟩') i++;
        return { from: left, to: right };
      }
      // sequence of atoms like "et" → <e,t>; a type variable 'a is one atom, so
      // the Lambda Calculator's <'a'r,'r> is <<'a,'r>,'r> (S91)
      const run = [];
      while (i < src.length && (/[a-zA-Z]/.test(src[i]) || src[i] === "'")) {
        if (src[i] === "'") { i++; let j = i; while (j < src.length && /[A-Za-z]/.test(src[j])) j++; run.push({ var: src.slice(i, j) }); i = j; }
        else run.push(src[i++]);
      }
      if (run.length === 0) return undefined;
      if (run.length === 1) return run[0];
      // expand run "et" → <e,t> right-assoc
      let t = run[run.length - 1];
      for (let k = run.length - 2; k >= 0; k--) t = { from: run[k], to: t };
      return t;
    }
    function type() {
      ws();
      let left = atom();
      ws();
      if (src[i] === '*' || src[i] === '×') { i++; const right = type(); return { prod: [left, right] }; }
      return left;
    }
    const r = type(); return r;
  }
  // S91: the Lambda Calculator types an n-place predicate ⟨σ×τ,ρ⟩; terms here are
  // curried (R(a,b) is R(a)(b)), so the type is read as ⟨σ,⟨τ,ρ⟩⟩.
  function lcCurry(t) {
    if (t == null || typeof t === 'string' || t.var) return t;
    if (t.prod) return { prod: [lcCurry(t.prod[0]), lcCurry(t.prod[1])] };
    if (t.from && t.from.prod) return lcCurry({ from: t.from.prod[0], to: { from: t.from.prod[1], to: t.to } });
    return { from: lcCurry(t.from), to: lcCurry(t.to) };
  }
  function typeToHTML(t) {
    if (typeof t === 'string') return '<span class="ty-atom">' + t + '</span>';
    if (t.var) return '<span class="ty-var">' + greekType(t.var) + '</span>';
    if (t.prod) return typeToHTML(t.prod[0]) + '<span class="ty-prod">×</span>' + typeToHTML(t.prod[1]);
    return '<span class="ty-ang">⟨</span>' + typeToHTML(t.from) + '<span class="ty-comma">,</span>' + typeToHTML(t.to) + '<span class="ty-ang">⟩</span>';
  }
  function typeToStr(t) {
    if (typeof t === 'string') return t;
    if (t.var) return greekType(t.var);
    if (t.prod) return typeToStr(t.prod[0]) + '×' + typeToStr(t.prod[1]);
    return '⟨' + typeToStr(t.from) + ',' + typeToStr(t.to) + '⟩';
  }
  const GREEK = { a: 'α', b: 'β', c: 'γ', d: 'δ', e: 'ε', f: 'ζ', A: 'α', B: 'β', C: 'γ' };
  function greekType(n) { return GREEK[n] || n; }

  function typeEqual(a, b, sub = {}) {
    if (typeof a === 'object' && a.var) { if (sub[a.var]) return typeEqual(sub[a.var], b, sub); sub[a.var] = b; return true; }
    if (typeof b === 'object' && b.var) { if (sub[b.var]) return typeEqual(a, sub[b.var], sub); sub[b.var] = a; return true; }
    if (typeof a === 'string' || typeof b === 'string') return a === b;
    if (a.prod && b.prod) return typeEqual(a.prod[0], b.prod[0], sub) && typeEqual(a.prod[1], b.prod[1], sub);
    if (a.from && b.from) return typeEqual(a.from, b.from, sub) && typeEqual(a.to, b.to, sub);
    return false;
  }
  const isFun = (t) => t && typeof t === 'object' && t.from !== undefined;

  // ---- pretty printer (HTML, journal style) -------------------------------
  // Precedence for bracketing: atom/app 5, ¬ 4, cmp 3, ∧ 2, ∨ 2, → 1, ↔ 0
  function prec(e) {
    switch (e.t) {
      case 'sym': case 'app': return 5;
      case 'not': return 4;
      case 'bin':
        if (CMP_OPS.includes(e.op)) return 3;
        if (TIGHT_OPS.includes(e.op) || e.op === '⊓') return 4; // ⊕ ∩ ∪ · and ⊓ bind tighter than comparison
        if (e.op === '∧') return 2;
        if (e.op === '∨') return 2;
        if (e.op === '→') return 1;
        return 0;
      case 'star': return 5;
      case 'partial': return 5;
      case 'gsum': return 5;
      case 'card': return 5;
      case 'def': return 0;
      case 'lam': case 'quant': return 0;
    }
    return 5;
  }
  // S114: the linked printer (toLinkedHTML) prints what toHTML prints, with each
  // token in a span that says what it is linked to: data-b, the binder it is or
  // is bound by (numbered in the order they are printed, so an outermost λ is
  // 1); data-n, on a binder, the variable it binds; data-v, the name of a free
  // variable; data-o, the origin mark of its node. A long formula may break
  // after a connective (wbr) before it breaks inside a name. Outside it `_lk` is null and the output is toHTML's, unchanged.
  let _lk = null;
  const isVarName = (n) => /^[A-Za-z]['‘’′]?$/.test(n) || /^[A-Za-z]\d+$/.test(n);
  const lkAttr = (k, v) => ' data-' + k + '="' + esc(String(v)).replace(/"/g, '&quot;') + '"';
  const lkTok = (html, e, extra) => (_lk ? '<span class="lk"' + (extra || '') + (e && e.o !== undefined ? lkAttr('o', e.o) : '') + '>' + html + '</span>' : html);
  function lkSym(name, e) {
    if (!_lk) return symHTML(name);
    const b = _lk.env.get(name);
    return lkTok(symHTML(name), e, b !== undefined ? lkAttr('b', b) : isVarName(name) ? lkAttr('v', name) : '');
  }
  // the binders `list` (each { v, e, html }), then what they scope over
  function lkBind(list, inner) {
    if (!_lk) return list.map((x) => x.html).join('') + inner();
    const old = _lk.env; let out = '';
    _lk.env = new Map(old);
    for (const x of list) { _lk.env.set(x.v, ++_lk.n); out += lkTok(x.html, x.e, lkAttr('b', _lk.n) + lkAttr('n', x.v)); }
    try { return out + inner(); } finally { _lk.env = old; }
  }
  function toLinkedHTML(e, mode) {
    const old = _lk; _lk = { env: new Map(), n: 0 };
    try { return toHTML(e, -1, mode); } finally { _lk = old; }
  }
  function symHTML(name) {
    // H&K intensional notation: the evaluation world w0 is written plain w (the
    // matrix world of ⟦·⟧^w); bound worlds stay w', w''. Only in hk mode.
    if (_disp === 'hk' && name === 'w0') return '<i class="lx-var lx-world">w</i>';
    // xN → x<sub>N</sub> for trace-index vars like x1, x2
    const nm = name.match(/^([A-Za-z]+)(\d+)$/);
    if (nm) {
      const base = nm[1], sub = nm[2];
      const bt = base.length === 1 ? '<i class="lx-var">' + esc(base) + '</i>' : '<span class="lx-const">' + esc(base) + '</span>';
      return bt + '<sub class="lx-sub">' + sub + '</sub>';
    }
    const isVar = name.length <= 2 && /^[A-Za-z]['‘]?$/.test(name);
    if (isVar) return '<i class="lx-var">' + esc(name) + '</i>';
    return '<span class="lx-const">' + esc(name) + '</span>';
  }
  function esc(s) { return s.replace(/[&<>]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;' }[c])); }

  // collect application spine: returns {head, args}
  function spine(e) { const args = []; let h = e; while (h.t === 'app') { args.unshift(h.arg); h = h.fn; } return { head: h, args }; }

  /**
   * AST node shapes (W14 documentation; no runtime effect):
   * @typedef {{t:'sym', name:string}} Sym
   * @typedef {{t:'lam', v:string, body:Node, dom?:Node}} Lam    dom = partial-λ domain condition
   * @typedef {{t:'app', fn:Node, arg:Node}} App
   * @typedef {{t:'not', e:Node}} Not
   * @typedef {{t:'bin', op:'∧'|'∨'|'→'|'↔'|'='|'≠'|'<'|'>'|'⊆'|'≤'|'⊕', l:Node, r:Node}} Bin
   * @typedef {{t:'quant', q:'∀'|'∃'|'ι', v:string, body:Node}} Quant
   * @typedef {{t:'partial', e:Node}} Partial   ∂-presupposition
   * @typedef {{t:'def', cond:Node, e:Node}} Def   definedness (H&K colon / C&C ∂∧)
   * @typedef {{t:'star', e:Node}} Star  ·  @typedef {{t:'gsum', e:Node}} Gsum  ·  @typedef {{t:'card', e:Node}} Card
   * @typedef {Sym|Lam|App|Not|Bin|Quant|Partial|Def|Star|Gsum|Card} Node
   * Types: string base ('e','t','v','i','s','n') | {var} display var | {from,to} | {prod:[a,b]}
   */
  let _disp = 'cc';   // notation mode for Def rendering: 'cc' (∂∧) or 'hk' (colon)
  // setNotation remains the DEFAULT-setter; the printers below save/restore the
  // mode when given an explicit one, so batch rendering in two notations can
  // no longer cross-contaminate (W14, review 1.5).
  function setNotation(mode) { if (typeof mode === 'string') _disp = mode; }
  const notation = () => _disp;
  function withNotation(mode, fn) {
    if (typeof mode !== 'string') return fn();
    const prev = _disp; _disp = mode;
    try { return fn(); } finally { _disp = prev; }
  }
  function toHTML(e, parentPrec = -1, mode) {
    return withNotation(mode, () => {
      if (_disp === 'aps') return _lk ? slLinked(e) : slPrint(e, SL_HTML);
      let s = render(e);
      if (prec(e) < parentPrec) s = lkTok('<span class="lx-paren">(</span>', e) + s + lkTok('<span class="lx-paren">)</span>', e);
      return s;
    });
  }
  const LP = '<span class="lx-paren">(</span>', RP = '<span class="lx-paren">)</span>', DOT = '<span class="lx-dot">.</span>';
  function render(e) {
    const op = (cls, g) => lkTok('<span class="lx-op lx-' + cls + '">' + g + '</span>', e);
    const T = (html) => lkTok(html, e);
    switch (e.t) {
      case 'sym': return lkSym(e.name, e);
      case 'app': {
        const { head, args } = spine(e);
        if (head.t === 'sym') {
          // predicate / function application: name(arg, arg)
          return lkSym(head.name, head) + T(LP) +
            args.map((a) => toHTML(a, -1)).join(T('<span class="lx-comma">, </span>')) +
            T(RP);
        }
        // (complex)(arg)(arg)
        return toHTML(head, 5) + args.map((a) => T(LP) + toHTML(a, -1) + T(RP)).join('');
      }
      case 'not': return op('neg', '¬') + toHTML(e.e, 4);
      case 'star': return op('star', '∗') + toHTML(e.e, 5);
      case 'partial': return op('partial', '∂') + T(LP) + toHTML(e.e, 0) + T(RP);
      case 'gsum': return op('gsum', '⊕') + toHTML(e.e, 5);
      case 'card': return op('card', '|') + toHTML(e.e, 0) + op('card', '|');
      case 'def': {
        // hk: H&K colon — "ψ defined iff φ" shown as φ : ψ (never reverts to ∂∧).
        // cc: the C&C ∂(φ) ∧ ψ form.
        if (colonDef(e)) return '<span class="lx-presup">' + toHTML(e.cond, 3) + '</span>' + T('<span class="lx-colon"> : </span>') + toHTML(e.e, 0);
        return render(keepO(Bin('∧', keepO(Partial(e.cond), e), e.e), e));
      }
      case 'bin': return toHTML(e.l, prec(e) + (e.op === '→' || e.op === '↔' ? 1 : 0)) + op(opClass(e.op), opGlyph(e.op)) + (_lk ? '<wbr>' : '') + toHTML(e.r, prec(e));
      case 'lam': {
        // partial λ (H&K): λx : φ . ψ
        if (e.dom) return lkBind([{ v: e.v, e, html: '<span class="lx-binder">λ' + varNoItalic(e.v) + '</span>' }], () => T('<span class="lx-colon"> : </span>') + toHTML(e.dom, 1) + T('<span class="lx-dot"> . </span>') + toHTML(e.body, 0));
        // gather lambda chain (stop at a partial λ)
        let chain = [], cur = e;
        while (cur.t === 'lam' && !cur.dom) { chain.push(cur); cur = cur.body; }
        if (_lk) return lkBind(chain.map((n) => ({ v: n.v, e: n, html: '<span class="lx-binder">λ' + varNoItalic(n.v) + '</span>' })), () => lkTok(DOT, chain[chain.length - 1]) + toHTML(cur, 0));
        return '<span class="lx-binder">' + chain.map((n) => 'λ' + varNoItalic(n.v)).join('') + '</span>' + DOT + toHTML(cur, 0);
      }
      case 'quant': return lkBind([{ v: e.v, e, html: '<span class="lx-binder">' + e.q + varNoItalic(e.v) + '</span>' }], () => T(DOT) + toHTML(e.body, 0));
    }
    return '';
  }
  // a bound variable as its occurrences are printed: the H&K notation writes w0 as w
  const boundName = (v) => (_disp === 'hk' && v === 'w0' ? 'w' : v);
  function varNoItalic(v) { return '<i class="lx-bv">' + esc(boundName(v)) + '</i>'; }
  function opGlyph(op) { return { '∧': '∧', '∨': '∨', '→': '→', '↔': '↔', '=': '=', '≠': '≠', '<': '<', '>': '>', '⊆': '⊆', '≤': '≤', '⊕': '⊕', '⊓': '⊓' }[op] || op; }
  function opClass(op) { return { '∧': 'and', '∨': 'or', '→': 'imp', '↔': 'iff', '=': 'eq', '≠': 'neq', '<': 'lt', '>': 'gt', '⊆': 'sub', '≤': 'leq', '⊕': 'oplus', '⊓': 'sqcap' }[op] || 'op'; }

  // plain unicode string (for inputs / comparison display)
  function toStr(e, parentPrec = -1, mode) {
    if (typeof mode === 'string') return withNotation(mode, () => toStr(e, parentPrec));
    if (_disp === 'aps') return slPrint(e, SL_STR);
    let s;
    switch (e.t) {
      case 'sym': s = (_disp === 'hk' && e.name === 'w0') ? 'w' : e.name; break;
      case 'app': {
        const { head, args } = spine(e);
        if (head.t === 'sym') s = head.name + '(' + args.map((a) => toStr(a, -1)).join(', ') + ')';
        else s = toStr(head, 5) + args.map((a) => '(' + toStr(a, -1) + ')').join('');
        break;
      }
      case 'not': s = '¬' + toStr(e.e, 4); break;
      case 'star': s = '∗' + toStr(e.e, 5); break;
      case 'partial': s = '∂(' + toStr(e.e, 0) + ')'; break;
      case 'gsum': s = '⊕' + toStr(e.e, 5); break;
      case 'card': s = '|' + toStr(e.e, 0) + '|'; break;
      case 'def': s = colonDef(e) ? (toStr(e.cond, 3) + ' : ' + toStr(e.e, 0)) : ('∂(' + toStr(e.cond, 0) + ') ∧ ' + toStr(e.e, 2)); break;
      case 'bin': s = toStr(e.l, prec(e) + (e.op === '→' || e.op === '↔' ? 1 : 0)) + ' ' + opGlyph(e.op) + ' ' + toStr(e.r, prec(e)); break;
      case 'lam': { if (e.dom) { s = 'λ' + boundName(e.v) + ' : ' + toStr(e.dom, 1) + ' . ' + toStr(e.body, 0); break; } let chain = [], cur = e; while (cur.t === 'lam' && !cur.dom) { chain.push(cur.v); cur = cur.body; } s = chain.map((v) => 'λ' + boundName(v)).join('') + '.' + toStr(cur, 0); break; }
      case 'quant': s = e.q + boundName(e.v) + '.' + toStr(e.body, 0); break;
    }
    if (prec(e) < parentPrec) s = '(' + s + ')';
    return s;
  }

  // ---- LaTeX printer (S10/W15) --------------------------------------------
  // Structural mirror of toStr: same precedence and parenthesization, so the
  // exported source reads exactly like the on-screen term. Math-mode output.
  const LATEX_SPECIALS = { '\\': '\\textbackslash{}', '{': '\\{', '}': '\\}', '$': '\\$', '&': '\\&', '#': '\\#', '^': '\\^{}', '_': '\\_', '%': '\\%', '~': '\\~{}' };
  function latexEscape(str) {
    return String(str).replace(/[\\{}$&#^_%~]/g, (c) => LATEX_SPECIALS[c]);
  }
  function symLaTeX(name) {
    if (_disp === 'hk' && name === 'w0') return 'w';
    if (name === '⊤') return '\\top ';
    if (name === '⊥') return '\\bot ';
    if (name === '∅') return '\\emptyset ';
    const nm = name.match(/^([A-Za-z]+)(\d+)$/);
    if (nm) {
      const base = nm[1].length === 1 ? nm[1] : '\\mathit{' + latexEscape(nm[1]) + '}';
      return base + '_{' + nm[2] + '}';
    }
    if (name.length <= 2 && /^[A-Za-z]['‘’′]?$/.test(name)) return name.replace(/[‘’′]/g, "'");
    return '\\mathit{' + latexEscape(name) + '}';
  }
  const LATEX_OPS = { '∧': '\\land', '∨': '\\lor', '→': '\\rightarrow', '↔': '\\leftrightarrow',
    '=': '=', '≠': '\\neq', '<': '<', '>': '>', '⊆': '\\subseteq', '≤': '\\leq', '⊕': '\\oplus', '⊓': '\\sqcap',
    '≥': '\\geq', '⊊': '\\subsetneq', '⊄': '\\not\\subseteq', '⊇': '\\supseteq', '⊋': '\\supsetneq', '⊅': '\\not\\supseteq',
    '∩': '\\cap', '∪': '\\cup', '·': '\\cdot' };
  function toLaTeX(e, parentPrec = -1, mode) {
    if (typeof mode === 'string') return withNotation(mode, () => toLaTeX(e, parentPrec));
    if (_disp === 'aps') return slPrint(e, SL_TEX);
    let s;
    switch (e.t) {
      case 'sym': s = symLaTeX(e.name); break;
      case 'app': {
        const { head, args } = spine(e);
        if (head.t === 'sym') s = symLaTeX(head.name) + '(' + args.map((a) => toLaTeX(a, -1)).join(', ') + ')';
        else s = toLaTeX(head, 5) + args.map((a) => '(' + toLaTeX(a, -1) + ')').join('');
        break;
      }
      case 'not': s = '\\lnot ' + toLaTeX(e.e, 4); break;
      case 'star': s = '{\\ast}' + toLaTeX(e.e, 5); break;
      case 'partial': s = '\\partial(' + toLaTeX(e.e, 0) + ')'; break;
      case 'gsum': s = '{\\textstyle\\bigoplus}' + toLaTeX(e.e, 5); break;
      case 'card': s = '\\lvert ' + toLaTeX(e.e, 0) + '\\rvert'; break;
      case 'def': s = colonDef(e) ? (toLaTeX(e.cond, 3) + ' : ' + toLaTeX(e.e, 0)) : ('\\partial(' + toLaTeX(e.cond, 0) + ') \\land ' + toLaTeX(e.e, 2)); break;
      case 'bin': s = toLaTeX(e.l, prec(e) + (e.op === '→' || e.op === '↔' ? 1 : 0)) + ' ' + (LATEX_OPS[e.op] || latexEscape(e.op)) + ' ' + toLaTeX(e.r, prec(e)); break;
      case 'lam': {
        if (e.dom) { s = '\\lambda ' + symLaTeX(e.v) + ' : ' + toLaTeX(e.dom, 1) + ' \\,.\\, ' + toLaTeX(e.body, 0); break; }
        let chain = [], cur = e;
        while (cur.t === 'lam' && !cur.dom) { chain.push(cur.v); cur = cur.body; }
        s = chain.map((v) => '\\lambda ' + symLaTeX(v)).join(' ') + '.' + toLaTeX(cur, 0);
        break;
      }
      case 'quant': {
        const q = { '∀': '\\forall', '∃': '\\exists', 'ι': '\\iota' }[e.q] || e.q;
        s = q + ' ' + symLaTeX(e.v) + '.' + toLaTeX(e.body, 0);
        break;
      }
      default: s = '';
    }
    if (prec(e) < parentPrec) s = '(' + s + ')';
    return s;
  }
  function typeToLaTeX(t) {
    if (typeof t === 'string') return t;
    if (t.var) { const g = { a: '\\alpha', b: '\\beta', c: '\\gamma', d: '\\delta', e: '\\varepsilon', A: '\\alpha', B: '\\beta', C: '\\gamma' }; return g[t.var] || t.var; }
    if (t.prod) return typeToLaTeX(t.prod[0]) + ' \\times ' + typeToLaTeX(t.prod[1]);
    return '\\langle ' + typeToLaTeX(t.from) + ',' + typeToLaTeX(t.to) + '\\rangle';
  }

  // ---- ASCII shortcuts → unicode (for student input) ----------------------
  function asciiToUnicode(str) {
    let s = str;
    // backslash codes
    const codes = [
      [/\\lambda|\\l\b/g, 'λ'], [/\\forall|\\all|\\A\b/g, '∀'], [/\\exists|\\E\b/g, '∃'],
      [/\\iota|\\i\b/g, 'ι'], [/\\and/g, '∧'], [/\\or/g, '∨'], [/\\not|\\neg/g, '¬'],
      [/\\to\b|\\imp\b/g, '→'], [/\\iff/g, '↔'], [/\\neq/g, '≠'],
      [/\\subseteq|\\sub\b/g, '⊆'], [/\\prec\b/g, '<'],
      [/\\leq\b/g, '≤'], [/\\oplus\b/g, '⊕'], [/\\star\b/g, '∗'],
      [/\\partial\b|\\dd\b/g, '∂'],
      [/\\top\b|\\verum\b/g, '⊤'], [/\\bot\b|\\falsum\b/g, '⊥'],
      [/\\sum\b/g, '⊕'],
    ];
    for (const [re, ch] of codes) s = s.replace(re, ch);
    // S81: bare words for the binders. The palette's Ctrl shortcuts are not
    // dependable (Ctrl+L and Ctrl+N are taken by the browser on Windows and
    // Linux), so every symbol needs a way to be typed in ASCII. Whole words
    // only, and the backslash forms above have already been consumed.
    s = s.replace(/\blambda\b/g, 'λ').replace(/\bforall\b/g, '∀')
         .replace(/\bexists\b/g, '∃').replace(/\biota\b/g, 'ι');
    // direct symbols. <-> MUST be substituted before ->, or "a <-> b" becomes
    // "a <→ b" and the biconditional is never produced (S81: it never was).
    s = s.replace(/<->/g, '↔').replace(/->/g, '→').replace(/&/g, '∧').replace(/~/g, '¬').replace(/<=/g, '≤');
    // Disjunction as a spaced pipe only: |x| is cardinality in this notation,
    // so a bare | cannot be rewritten.
    s = s.replace(/ \| /g, ' ∨ ');
    // note: we intentionally do NOT auto-convert bare L/E/A/V to avoid breaking
    // multi-letter identifiers; the palette + backslash codes handle binders.
    return s;
  }

  // safe parse → returns {ok, ast, error}. `mode` (S86, optional) reads the
  // source in that notation whatever the current default is; loaders pass the
  // worksheet's own notation so parsing never depends on what is on screen.
  // S91: `opts.syntax === 'lc'` reads it as the Lambda Calculator does (see
  // "the Lambda Calculator reader"); opts.single for single letter identifiers.
  function tryParse(src, mode, opts) {
    if (opts && opts.syntax === 'lc') {
      const prev = _lc; _lc = { single: !!opts.single };
      try { return withNotation(mode, () => { try { return { ok: true, ast: parseCore(lcToUnicode(src)) }; } catch (e) { return { ok: false, error: e.message || 'Parse error' }; } }); }
      finally { _lc = prev; }
    }
    return withNotation(mode, () => {
      try { return { ok: true, ast: parse(asciiToUnicode(src)) }; }
      catch (e) { return { ok: false, error: e.message || 'Parse error' }; }
    });
  }


  // What a word in a tree is drawn from. A word of letters is that word: read as a
  // formula, AGENT was a binder over G and stood in the tree as ∀G.ENT (S155).
  // Anything else (a_pred, ∅D, T₁) is set as notation.
  const wordSource = (w) => (/^\p{L}{2,}$/u.test(String(w || '')) ? { ast: Sym(w) } : { src: w });

  // A condition written ∂(φ) ∧ ψ, as the presupposition of ψ: what the engine has
  // itself where a partial function was applied (Def). As typed it is a
  // conjunction, and stays where it is when the formula is put under an operator.
  function presupposed(e) {
    const go = (x) => {
      if (!x || typeof x !== 'object') return x;
      if (Array.isArray(x)) return x.map(go);
      if (!x.t) return x;
      const y = Object.assign({}, x);
      for (const k of ['fn', 'arg', 'l', 'r', 'e', 'body', 'dom', 'cond']) if (y[k] && typeof y[k] === 'object') y[k] = go(y[k]);
      if (y.t !== 'bin' || y.op !== '∧') return y;
      if (y.l.t === 'partial') return Def(y.l.e, y.r);
      return y.r.t === 'partial' ? Def(y.r.e, y.l) : y;
    };
    return floatDef(go(e));
  }
  const hasDef = (e) => !!e && typeof e === 'object' && (e.t === 'def' || ['fn', 'arg', 'l', 'r', 'e', 'body', 'dom', 'cond'].some((k) => hasDef(e[k])));

  // ---- SL: the symbolic logic of the 'aps' idiom (S86) ----------------------
  // Altshuler, Parsons & Schwarzschild, A Course in Semantics (2019), §2.5 and
  // §3.5.2. An SL expression is an ordinary term under three conventions:
  //   (π ⊓ π′)       Bin('⊓', π, π′)                               never expanded in a stored term
  //   [Q u: φ]       App(Sym('§Q'), Lam(u, φ))                     a quantifier awaiting its scope
  //   [Q u: φ](ψ)    App(App(Sym('§Q'), Lam(u, φ)), Lam(u, ψ))
  // Binding is Lam's, so substitution, α-equivalence and normalisation need no
  // new cases. The quantifier symbols and ⊓ stay primitive in every stored term:
  // slUnfold rewrites them into the core language, and only equivACη calls it,
  // so the printer never has to recover [∀x: φ](ψ) from ∀x.(φ → ψ). The '§' in a
  // symbol's name cannot be typed in either reader, so nothing collides with it.
  const SL_QDEF = {                      // label → definition in the core language
    '∀': 'λP.λQ.∀x.(P(x) → Q(x))',
    '∃': 'λP.λQ.∃x.(P(x) ∧ Q(x))',
    'No': 'λP.λQ.¬∃x.(P(x) ∧ Q(x))',
    'The': 'λP.λQ.∃x.((∀y.(P(y) ↔ y = x)) ∧ Q(x))',   // the book's THE: exactly one φ, and it is ψ
  };
  const slQuantSym = (label) => (SL_QDEF[label] !== undefined ? Sym('§' + label) : null);
  // label of a quantifier symbol ('∀', '∃', 'No', 'The'), or undefined
  const slQuantLabel = (name) => (typeof name === 'string' && name[0] === '§' && SL_QDEF[name.slice(1)] !== undefined ? name.slice(1) : undefined);
  const slIsQuantSym = (e) => !!e && e.t === 'sym' && slQuantLabel(e.name) !== undefined;
  const slIsPrefix = (e) => !!e && e.t === 'app' && slIsQuantSym(e.fn) && e.arg.t === 'lam' && !e.arg.dom;
  const slIsQuantified = (e) => !!e && e.t === 'app' && slIsPrefix(e.fn) && e.arg.t === 'lam' && !e.arg.dom;
  // The translation of "not" is the symbol ¬. As a term it is λφ.¬φ, so Merge with
  // a formula is plain application and β-reduction gives ¬(φ).
  const slNeg = () => Lam('φ', Not(Sym('φ')));
  const slIsNeg = (e) => !!e && e.t === 'lam' && !e.dom && e.body.t === 'not' && e.body.e.t === 'sym' && e.body.e.name === e.v;

  function tokenizeSL(src) {
    const toks = []; let i = 0;
    while (i < src.length) {
      const c = src[i];
      if (/\s/.test(c)) { i++; continue; }
      if ('()[]:.'.includes(c)) { toks.push({ k: c }); i++; continue; }
      if (c === '∧' || c === '&') { toks.push({ k: '&' }); i++; continue; }
      if (c === '⊓' || c === '∩' || c === '^') { toks.push({ k: '⊓' }); i++; continue; }   // ⊓ is the book's symbol; ∩ and ^ are typing aliases
      if (c === '¬' || c === '~') { toks.push({ k: '¬' }); i++; continue; }
      if (c === 'λ') { toks.push({ k: 'λ' }); i++; continue; }
      if (c === '∀' || c === '∃') { toks.push({ k: 'id', v: c }); i++; continue; }
      // No ASCII binder letters: In, At, Is and Ex are ordinary SL names here.
      if (/[A-Za-z]/.test(c)) {
        let j = i + 1; while (j < src.length && /[A-Za-z0-9_'’]/.test(src[j])) j++;
        toks.push({ k: 'id', v: src.slice(i, j) }); i = j; continue;
      }
      if ('∨→↔'.includes(c)) throw new ParseError('SL has no “' + c + '”: its connectives are ¬, & and ⊓');
      throw new ParseError('Unexpected character “' + c + '”');
    }
    return toks;
  }
  // precedence (low→high): & , ⊓ , ¬ , application , atom
  function parseSL(src) {
    const t = tokenizeSL(src); let p = 0;
    const peek = () => t[p], next = () => t[p++];
    const expect = (k) => { if (!peek() || peek().k !== k) throw new ParseError('Expected ' + k); return next(); };
    function expr() { let l = cap(); while (peek() && peek().k === '&') { next(); l = Bin('∧', l, cap()); } return l; }
    function cap() { let l = unary(); while (peek() && peek().k === '⊓') { next(); l = Bin('⊓', l, unary()); } return l; }
    function unary() {
      if (peek() && peek().k === '¬') {
        next();
        if (!peek() || peek().k === ')' || peek().k === ']') return slNeg();   // the bare symbol, as in: not ⇝ ¬
        return Not(unary());
      }
      return post();
    }
    function post() {
      let h = prim();
      while (peek() && peek().k === '(') {
        next(); const a = expr(); expect(')');
        // a quantifier binds its variable in the scope written after it
        h = slIsPrefix(h) ? App(h, Lam(h.arg.v, a)) : App(h, a);
      }
      return h;
    }
    function prim() {
      const k = peek();
      if (!k) throw new ParseError('Unexpected end of expression');
      if (k.k === '(') { next(); const e = expr(); expect(')'); return e; }
      if (k.k === '[') {
        next();
        const q = expect('id').v, qs = slQuantSym(q);
        if (!qs) throw new ParseError('“' + q + '” is not a quantifier symbol (∀, ∃, No, The)');
        const u = expect('id').v; expect(':');
        const r = expr(); expect(']');
        return App(qs, Lam(u, r));
      }
      if (k.k === 'λ') { next(); const u = expect('id').v; if (peek() && peek().k === '.') next(); return Lam(u, expr()); }
      if (k.k === 'id') {
        next();
        const qs = slQuantSym(k.v);
        // a quantifier symbol on its own, as in: every ⇝ ∀
        if (qs && (k.v === '∀' || k.v === '∃' || !peek())) return qs;
        return Sym(k.v);
      }
      throw new ParseError('Unexpected token');
    }
    const e = expr();
    if (p < t.length) throw new ParseError('Unexpected trailing input');
    return e;
  }

  // One printer, three surfaces. `k` supplies the surface (plain text, HTML, LaTeX).
  const slFlat = (e, op) => (e.t === 'bin' && e.op === op) ? [...slFlat(e.l, op), ...slFlat(e.r, op)] : [e];
  const SL_STR = {
    sym: (n) => n, lp: '(', rp: ')', lb: '[', rb: ']', and: ' & ', cap: ' ⊓ ', neg: '¬',
    lam: (v) => 'λ' + v + '.', q: (q, v) => (q.length === 1 ? q + v : q + ' ' + v) + ': ',
    core: (e) => toStr(e, 5, 'cc'),
  };
  const SL_HTML = {
    sym: (n) => symHTML(n),
    lp: '<span class="lx-paren">(</span>', rp: '<span class="lx-paren">)</span>',
    lb: '<span class="lx-paren">[</span>', rb: '<span class="lx-paren">]</span>',
    and: '<span class="lx-op lx-and">&amp;</span>', cap: '<span class="lx-op lx-sqcap">⊓</span>',
    neg: '<span class="lx-op lx-neg">¬</span>',
    lam: (v) => '<span class="lx-binder">λ' + varNoItalic(v) + '</span><span class="lx-dot">.</span>',
    q: (q, v) => '<span class="lx-binder">' + esc(q) + (q.length === 1 ? '' : ' ') + varNoItalic(v) + '</span><span class="lx-colon">: </span>',
    core: (e) => toHTML(e, 5, 'cc'),
  };
  const SL_TEX_Q = { '∀': '\\forall ', '∃': '\\exists ', 'No': '\\mathrm{No}\\,', 'The': '\\mathrm{The}\\,' };
  const SL_TEX = {
    sym: (n) => (SL_TEX_Q[n] ? SL_TEX_Q[n].trim() : symLaTeX(n)), lp: '(', rp: ')', lb: '[', rb: ']',
    and: ' \\mathbin{\\&} ', cap: ' \\sqcap ', neg: '\\lnot ',
    lam: (v) => '\\lambda ' + symLaTeX(v) + '.', q: (q, v) => SL_TEX_Q[q] + symLaTeX(v) + '\\colon ',
    core: (e) => toLaTeX(e, 5, 'cc'),
  };
  // `abbrev` applies the book's convention (27): no parentheses inside a chain of ⊓ or of &.
  function slPrint(e, k, abbrev) {
    const P = (x) => slPrint(x, k, abbrev);
    switch (e.t) {
      case 'sym': { const q = slQuantLabel(e.name); return k.sym(q !== undefined ? q : e.name); }
      case 'lam': return slIsNeg(e) ? k.neg : (e.dom ? k.core(e) : k.lam(e.v) + P(e.body));
      case 'not': return k.neg + ((e.e.t === 'bin' && (e.e.op === '∧' || e.e.op === '⊓')) ? P(e.e) : k.lp + P(e.e) + k.rp);
      case 'bin': {
        if (e.op !== '∧' && e.op !== '⊓') return k.core(e);
        return k.lp + (abbrev ? slFlat(e, e.op) : [e.l, e.r]).map(P).join(e.op === '∧' ? k.and : k.cap) + k.rp;
      }
      case 'app': {
        if (slIsQuantified(e)) {
          const u = e.fn.arg.v;
          const scope = e.arg.v === u ? e.arg.body : subst(e.arg.body, e.arg.v, Sym(u));
          return k.lb + k.q(slQuantLabel(e.fn.fn.name), u) + P(e.fn.arg.body) + k.rb + k.lp + P(scope) + k.rp;
        }
        if (slIsPrefix(e)) return k.lb + k.q(slQuantLabel(e.fn.name), e.arg.v) + P(e.arg.body) + k.rb;
        return ((e.fn.t === 'lam' && !slIsNeg(e.fn)) ? k.lp + P(e.fn) + k.rp : P(e.fn)) + k.lp + P(e.arg) + k.rp;
      }
    }
    return k.core(e);     // a node SL does not have: show it in the core notation
  }
  // S114: slPrint(e, SL_HTML) for the linked printer
  function slLinked(e) {
    const T = (html, at) => lkTok(html, at || e), K = SL_HTML;
    const q = (at, sym, v) => ({ v, e: at, html: K.q(slQuantLabel(sym), v) });
    switch (e.t) {
      case 'sym': { const l = slQuantLabel(e.name); return l !== undefined ? T(K.sym(l)) : lkSym(e.name, e); }
      case 'lam': return slIsNeg(e) ? T(K.neg) : e.dom ? K.core(e) : lkBind([{ v: e.v, e, html: K.lam(e.v) }], () => slLinked(e.body));
      case 'not': return T(K.neg) + ((e.e.t === 'bin' && (e.e.op === '∧' || e.e.op === '⊓')) ? slLinked(e.e) : T(K.lp) + slLinked(e.e) + T(K.rp));
      case 'bin': return (e.op !== '∧' && e.op !== '⊓') ? K.core(e) : T(K.lp) + slLinked(e.l) + T(e.op === '∧' ? K.and : K.cap) + slLinked(e.r) + T(K.rp);
      case 'app': {
        if (slIsQuantified(e)) {
          const d = e.fn, u = d.arg.v;
          return T(K.lb, d) + lkBind([q(d, d.fn.name, u)], () => slLinked(d.arg.body) + T(K.rb, d) + T(K.lp) + slLinked(e.arg.v === u ? e.arg.body : subst(e.arg.body, e.arg.v, Sym(u))) + T(K.rp));
        }
        if (slIsPrefix(e)) return T(K.lb) + lkBind([q(e, e.fn.name, e.arg.v)], () => slLinked(e.arg.body) + T(K.rb));
        return ((e.fn.t === 'lam' && !slIsNeg(e.fn)) ? T(K.lp) + slLinked(e.fn) + T(K.rp) : slLinked(e.fn)) + T(K.lp) + slLinked(e.arg) + T(K.rp);
      }
    }
    return K.core(e);
  }
  function slToStr(e, abbrev) { return slPrint(e, SL_STR, !!abbrev); }

  // SL → the core language, by the definition of each symbol.
  function slHas(e) {
    if (!e || typeof e !== 'object') return false;
    switch (e.t) {
      case 'sym': return slQuantLabel(e.name) !== undefined;
      case 'app': return slHas(e.fn) || slHas(e.arg);
      case 'lam': return slHas(e.body) || (!!e.dom && slHas(e.dom));
      case 'quant': return slHas(e.body);
      case 'bin': return e.op === '⊓' || slHas(e.l) || slHas(e.r);
      case 'def': return slHas(e.cond) || slHas(e.e);
      case 'not': case 'star': case 'partial': case 'gsum': case 'card': return slHas(e.e);
    }
    return false;
  }
  function slUnfold(e) {
    if (!slHas(e)) return e;
    switch (e.t) {
      case 'sym': return parseCore(SL_QDEF[slQuantLabel(e.name)]);
      case 'app': return App(slUnfold(e.fn), slUnfold(e.arg));
      case 'lam': return Lam(e.v, slUnfold(e.body), e.dom ? slUnfold(e.dom) : undefined);
      case 'quant': return Quant(e.q, e.v, slUnfold(e.body));
      case 'not': return Not(slUnfold(e.e));
      case 'def': return Def(slUnfold(e.cond), slUnfold(e.e));
      case 'star': return { t: 'star', e: slUnfold(e.e) };
      case 'partial': return Partial(slUnfold(e.e));
      case 'gsum': return Gsum(slUnfold(e.e));
      case 'card': return Card(slUnfold(e.e));
      case 'bin': {
        const l = slUnfold(e.l), r = slUnfold(e.r);
        if (e.op !== '⊓') return Bin(e.op, l, r);
        // (π ⊓ π′) := λz.(π(z) ∧ π′(z)), the book's conjunction equivalence
        const z = freshName('z', new Set([...freeVars(l), ...freeVars(r)]));
        return Lam(z, Bin('∧', App(l, Sym(z)), App(r, Sym(z))));
      }
    }
    return e;
  }

  // ---- variable prettification -----------------------------------------------
  // Renames xN-style bound variables (like x1, x2 from QR traces) to simple
  // letters (x, y, z, …) when the term is in normal form and renaming is safe.
  const SIMPLE_VARS = ['x','y','z','u','v','w','p','q','r','s','n','m'];
  // Higher-type variable names (for bound vars used in function position, e.g.
  // a generalized quantifier produced by RaiseS/RaiseO). Matches the textbook
  // convention of capitals for higher types.
  const HIGH_VARS = ['P','Q','R','X','Y','Z','F','G','H','K'];
  // True if bound variable `v` is ever applied as a function head inside `e`
  // (i.e. occurs as v(...)), meaning v is higher-typed and should read as a capital.
  function appliedAsFn(e, v) {
    switch (e.t) {
      case 'app':
        if (e.fn.t === 'sym' && e.fn.name === v) return true;
        return appliedAsFn(e.fn, v) || appliedAsFn(e.arg, v);
      case 'lam':
      case 'quant':
        if (e.v === v) return false;           // shadowed below this binder
        return appliedAsFn(e.body, v);
      case 'not': return appliedAsFn(e.e, v);
      case 'bin': return appliedAsFn(e.l, v) || appliedAsFn(e.r, v);
      default: return false;
    }
  }
  function prettifyVars(term) {
    if (!isNormal(term)) return term;
    // Seed reserved names with ALL variable names in the term (free AND bound),
    // so renaming a binder can never collide with another binder still named with
    // a simple letter (e.g. abstracting x₁ when ∃x already binds x in the body).
    const usedNames = new Set(freeVars(term));
    (function collect(e) {
      if (!e || typeof e !== 'object') return;
      switch (e.t) {
        case 'sym': usedNames.add(e.name); break;
        case 'app': collect(e.fn); collect(e.arg); break;
        case 'not': collect(e.e); break;
        case 'star': collect(e.e); break;
        case 'partial': collect(e.e); break;
        case 'gsum': collect(e.e); break;
        case 'card': usedNames.add('|'); collect(e.e); break;
        case 'def': collect(e.cond); collect(e.e); break;
        case 'bin': collect(e.l); collect(e.r); break;
        case 'lam': case 'quant': usedNames.add(e.v); if (e.dom) collect(e.dom); collect(e.body); break;
      }
    })(term);
    function pickSimple(hint) {
      const base = hint[0];           // e.g. 'x' from 'x1'
      if (!usedNames.has(base)) { usedNames.add(base); return base; }
      for (const s of SIMPLE_VARS) if (!usedNames.has(s)) { usedNames.add(s); return s; }
      return hint;                    // fallback: keep as-is
    }
    function pickHigh(hint) {
      for (const s of HIGH_VARS) if (!usedNames.has(s)) { usedNames.add(s); return s; }
      return hint;
    }
    // S148: a new name holds under its binder only, so a free variable beside the
    // binder keeps its own ((λw0.φ) = ψ(w0)). `chosen` gives binders of one name
    // the same new name wherever they stand.
    const chosen = new Map();
    function walk(e, env) {
      switch (e.t) {
        case 'sym': return Sym(env.get(e.name) || e.name);
        case 'app': return App(walk(e.fn, env), walk(e.arg, env));
        case 'not': return Not(walk(e.e, env));
        case 'star': return { t: 'star', e: walk(e.e, env) };
        case 'partial': return { t: 'partial', e: walk(e.e, env) };
        case 'gsum': return { t: 'gsum', e: walk(e.e, env) };
        case 'card': return { t: 'card', e: walk(e.e, env) };
        case 'def': return Def(walk(e.cond, env), walk(e.e, env));
        case 'bin': return Bin(e.op, walk(e.l, env), walk(e.r, env));
        case 'lam':
        case 'quant': {
          const oldV = e.v;
          let newV = chosen.get(oldV) || oldV;
          // promote a lowercase var that's applied as a function to a capital
          // (higher type — e.g. a raised generalized quantifier)
          const isHigh = /^[a-z]/.test(oldV) && appliedAsFn(e.body, oldV);
          if (isHigh && !chosen.has(oldV)) newV = pickHigh(oldV);
          // only simplify xN-style vars (single-letter base + digits)
          else if (/^[a-z]\d+$/.test(oldV) && !chosen.has(oldV)) newV = pickSimple(oldV);
          else usedNames.add(newV); // reserve even non-prettified bound vars so inner binders can't steal the name
          chosen.set(oldV, newV);
          const newEnv = new Map(env).set(oldV, newV);
          const newBody = walk(e.body, newEnv);
          const newDom = e.dom ? walk(e.dom, newEnv) : undefined;
          return e.t === 'lam' ? Lam(newV, newBody, newDom) : Quant(e.q, newV, newBody);
        }
      }
      return e;
    }
    return walk(term, new Map());
  }

// Universal module footer (W13f): browsers get window.LC exactly as before;
// Node (require) and PocketBase's embedded JS runtime get module.exports.
const LC_API = {
    VERSION: (typeof COMPOSE_VERSION !== 'undefined' ? COMPOSE_VERSION : '1.0.0'),
    Sym, Lam, App, Not, Bin, Quant, Partial, Gsum, Card, Def,
    parse, parseCore, tokenize, tryParse, asciiToUnicode, setNotation, notation, withNotation,
    // SL, the 'aps' notation (S86)
    parseSL, slToStr, slUnfold, slQuantSym, slQuantLabel, slIsQuantSym, slIsPrefix, slIsQuantified, slNeg, slIsNeg,
    freeVars, subst, betaStep, normalize, normalizeInfo, simplifyBool, isNormal, findRedex, reduceAt, floatDef, presupposed, hasDef, wordSource,
    // the Lambda Calculator reader and its exercises (S91)
    lcToUnicode, lcGreek, lcEscape, lcCurry, redexPaths, nodeAt, betaCaptures, alphaVariantAt,
    toLaTeX, typeToLaTeX,
    alphaEqual, alphaEqualAC, equiv, prettifyVars, etaReduce, equivACη,
    parseType, typeToHTML, typeToStr, typeEqual, isFun,
    toHTML, toLinkedHTML, toStr,
  };
if (typeof window !== 'undefined') window.LC = LC_API;
if (typeof module !== 'undefined' && module.exports) module.exports = LC_API;
})();
