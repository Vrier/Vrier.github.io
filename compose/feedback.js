/* Copied unchanged from Vrier/compose compose/feedback.js at commit ecd5309 (COMPOSE v1.5.0),
   for the homepage demo (compose/demo.html). To refresh: copy the file again. */
/* ===========================================================================
   COMPOSE — what is wrong with an answer (S120)

   Two questions about a formula a student has written, answered from the
   formula and the step it belongs to. Nothing here is written for an exercise.

     unreadable(set, src)            why the reader cannot read it, or null when
                                     it can: a bracket left open, two formulas
                                     side by side, a symbol there is none of
     diagnose(set, answer, wanted, step)
                                     what is wrong with one that can be read and
                                     is not the answer: { kind, msg } or null

   `diagnose` looks for a repair: a small change that turns the student's own
   formula into the right one (another connective, two arguments changed round,
   one variable for another), and for the ways a step is left half done (the
   function itself, the variable still free, the argument put in for another λ).
   What it says is therefore true of the formula in front of it, and it points
   at the place without giving the repair. When no single change does it, it
   falls back on the names, the number of arguments and the types, and then on
   null, for which the caller has its general message.

   Plain JS, loaded after lcformat.js.
   =========================================================================== */
(function () {
  const E = window.LC, F = window.LCFormat;
  const PARTS = ['dom', 'cond', 'fn', 'arg', 'l', 'r', 'body', 'e'];
  const quote = (s) => '“' + s + '”';

  /* ---- an answer that cannot be read --------------------------------------- */
  // What to type for a symbol the reader has not got.
  const INSTEAD = { '^': ['∧', '&'], '⋀': ['∧', '&'], 'Λ': ['λ', 'L'], '!': ['¬', '~'], '−': ['¬', '~'], '⇒': ['→', '->'], '⟹': ['→', '->'], '⟶': ['→', '->'], '⊃': ['→', '->'],
    '⇔': ['↔', '<->'], '≡': ['↔', '<->'], '⋁': ['∨', 'V'], '·': ['the dot after a variable', '.'], '•': ['the dot after a variable', '.'] };
  const words = (t) => (t.k === 'colon' ? ':' : t.k === 'neg' ? '¬' : t.k === 'star' ? '∗' : t.k === 'partial' ? '∂' : t.k === 'bar' ? '|' : t.v || t.k);
  // the last few tokens before place i, as they read
  function before(toks, i) {
    let from = Math.max(0, i - 6);
    while (from < i - 1 && [')', ']', ',', '.', 'op', 'colon'].indexOf(toks[from].k) !== -1) from++;
    if (from > 0 && toks[from].k === 'var') from--;
    return (from > 0 ? '… ' : '') + toks.slice(from, i).map((t) => (t.k === 'op' ? ' ' + t.v + ' ' : t.k === ',' ? ', ' : words(t))).join('').trim();
  }
  const CLOSES = { '(': ')', '[': ']' };
  const GENERAL = 'This cannot be read as a formula yet. Check the brackets and operators.';
  // brackets alone, for the notations whose grammar is not walked below
  function brackets(src) {
    const open = [];
    for (const c of src) {
      if (CLOSES[c]) open.push(c);
      else if (c === ')' || c === ']') {
        if (!open.length) return 'There is a ' + quote(c) + ' too many.';
        const o = open.pop();
        if (CLOSES[o] !== c) return 'A ' + quote(o) + ' is closed by a ' + quote(c) + '.';
      }
    }
    return open.length ? 'A ' + quote(open[open.length - 1]) + ' is never closed.' : null;
  }
  // Walk the tokens as the reader does, and put the first thing that cannot
  // come next into words. null when every token can.
  function walk(toks) {
    const open = [];
    let need = true;                            // a formula has to come next
    for (let i = 0; i < toks.length; i++) {
      const t = toks[i], prev = toks[i - 1], top = open[open.length - 1];
      const beside = () => {
        const a = prev.k === ')' || prev.k === ']' ? before(toks, i) : words(prev);
        const b = t.k === 'binder' ? t.v + (toks[i + 1] && toks[i + 1].k === 'var' ? toks[i + 1].v : '') : words(t);
        return quote(a) + ' and ' + quote(b) + ' stand side by side.' + (prev.k === 'id' && t.k === 'id'
          ? ' To apply one to the other, use brackets: ' + prev.v + '(' + t.v + '). Otherwise a connective goes between them.' : ' A connective goes between two formulas.');
      };
      switch (t.k) {
        case 'binder': {
          if (!need) return beside();
          const v = toks[i + 1], b = t.v;
          if (!v || v.k !== 'var') return b + ' needs a variable after it, as in ' + b + 'x.';
          i++;
          const n = toks[i + 1];
          if (n && n.k === ',') return 'After ' + b + v.v + ' comes a dot, not a comma: ' + b + v.v + '. …';
          if (n && n.k === '.') i++;
          else if (n && n.k === 'colon' && b === 'λ') i++;
          if (!toks[i + 1]) return 'Nothing follows ' + b + v.v + '. The formula it binds into is missing.';
          break;
        }
        case 'id':
          if (!need && t.v === 'V') { need = true; break; }
          if (!need) return beside();
          need = false; break;
        case 'neg': case 'star': case 'partial':
          if (!need) return beside();
          break;
        case 'op':
          if (need && (t.v === '⊕' || t.v === '>')) break;
          if (need) {
            if (prev && prev.k === 'op') return quote(prev.v) + ' and ' + quote(t.v) + ' stand side by side. A formula goes between them.';
            return 'Nothing stands before the ' + quote(t.v) + (prev ? ' that follows ' + quote(before(toks, i)) : '') + '.';
          }
          need = true; break;
        case '(':
          open.push({ k: '(', i, args: !need }); need = true; break;
        case '[':
          if (!need) return prev.k === 'id' ? 'An argument goes in round brackets: ' + words(prev) + '( … ).' : beside();
          open.push({ k: '[', i }); need = true; break;
        case ')': case ']':
          if (!top) return 'There is a ' + quote(t.k) + ' too many, after ' + quote(before(toks, i)) + '.';
          if (top.k === '|') return 'The ' + quote('|') + (top.i ? ' after ' + quote(before(toks, top.i)) : ' at the start') + ' is never closed.';
          if (CLOSES[top.k] !== t.k) return 'The ' + quote(top.k) + (top.i ? ' after ' + quote(before(toks, top.i)) : ' at the start') + ' is closed by a ' + quote(t.k) + '.';
          if (need) return prev === toks[top.i] ? 'There is nothing between the brackets' + (top.i ? ' after ' + quote(before(toks, top.i)) : '') + '.'
            : 'Nothing follows the ' + quote(words(prev)) + ' before the ' + quote(t.k) + '.';
          open.pop(); need = false; break;
        case ',':
          if (need) return 'An argument is missing before a comma.';
          if (!top || !top.args) return 'A comma only stands between arguments, as in love(x, y). Here it follows ' + quote(before(toks, i)) + '.';
          need = true; break;
        case '.':
          return 'A dot only follows the variable of a λ or a quantifier, as in λx. Here it follows ' + quote(before(toks, i)) + '.';
        case 'colon':
          if (need) return 'Nothing stands before the ' + quote(':') + '.';
          need = true; break;
        case 'bar':                             // |x|: a bar opens where a formula has to come, and closes one otherwise (S155)
          if (need) { open.push({ k: '|', i }); break; }
          if (!top || top.k !== '|') return beside();
          open.pop(); break;
        default: return undefined;
      }
    }
    if (open.length) { const o = open[open.length - 1]; return 'The ' + quote(o.k) + (o.i ? ' after ' + quote(before(toks, o.i)) : ' at the start') + ' is never closed.'; }
    if (need) return toks.length ? 'Nothing follows the last ' + quote(words(toks[toks.length - 1])) + '.' : 'There is no formula here yet.';
    return null;
  }
  function unreadable(set, src) {
    if (!String(src || '').trim()) return 'There is no formula here yet.';
    const r = F.parseIn(set, src);
    if (r.ok) return null;
    const odd = /^Unexpected character “(.+)”$/u.exec(r.error || '');
    if (odd) {
      const c = odd[1], x = INSTEAD[c];
      return quote(c) + ' is not a symbol here.' + (x && !(set && set.idiom) ? ' For ' + x[0] + ', type ' + x[1] : c === '{' || c === '}' ? ' Use ( ) or [ ]' : '') + (x || c === '{' || c === '}' ? '.' : '');
    }
    if (set && (set.idiom || F.isLC(set))) return brackets(src) || (/^(SL has|“)/.test(r.error || '') ? r.error.replace(/\.?$/, '.') : GENERAL);
    let says;
    try { says = walk(E.tokenize(E.asciiToUnicode(src))); } catch (e) { says = null; }
    return says || brackets(src) || GENERAL;
  }

  // A student's => and <=> are the arrows → and ↔. The engine reads = and >,
  // the prefix of a generalised sum, so this is left alone where one is wanted.
  // x₁, as the page prints it, is x1 to the reader.
  function tidy(src, wanted) {
    const sum = wanted && nodesOf(wanted).some((n) => n.e.t === 'gsum');
    src = String(src).replace(/[₀-₉]/g, (d) => '0123456789'['₀₁₂₃₄₅₆₇₈₉'.indexOf(d)]);
    return sum ? src : src.replace(/<=>/g, '<->').replace(/=>/g, '->');
  }

  /* ---- an answer that is not the right one --------------------------------- */
  // every subterm: { at: path, e, env: the variables bound over it }
  function nodesOf(term) {
    const out = [];
    (function go(e, at, env) {
      out.push({ at, e, env });
      const inner = e.v ? env.concat([e.v]) : env;
      for (const p of PARTS) if (e[p] && typeof e[p] === 'object') go(e[p], at.concat(p), inner);
    })(term, [], []);
    return out;
  }
  function put(term, at, f) {
    if (!at.length) return f(term);
    return Object.assign({}, term, { [at[0]]: put(term[at[0]], at.slice(1), f) });
  }
  const headOf = (e) => { let h = e, n = 0; while (h.t === 'app') { h = h.fn; n++; } return { h, n }; };
  const isApp = (e) => e.t === 'app';
  // the predication a node stands in, whole, for pointing at a variable or a name
  function around(term, at) {
    const path = [term];
    for (const p of at) path.push(path[path.length - 1][p]);
    let i = path.length - 2;
    while (i >= 0 && !(isApp(path[i]) || (path[i].t === 'bin' && !'∧∨→↔'.includes(path[i].op)))) i--;
    if (i < 0) return null;
    while (i > 0 && at[i - 1] === 'fn') i--;
    return path[i];
  }
  const near = (a, b) => {                      // one letter's difference, or two in a long name
    if (a.toLowerCase() === b.toLowerCase()) return true;
    const max = b.length > 6 ? 2 : b.length > 2 ? 1 : 0;
    if (Math.abs(a.length - b.length) > max) return false;
    let row = Array.from({ length: b.length + 1 }, (_, i) => i);
    for (let i = 1; i <= a.length; i++) {
      const next = [i];
      for (let j = 1; j <= b.length; j++) next[j] = Math.min(row[j] + 1, next[j - 1] + 1, row[j - 1] + (a[i - 1] === b[j - 1] ? 0 : 1));
      row = next;
    }
    return row[b.length] <= max;
  };

  // `step`: { rule: 'FA' | 'PM' | 'PA' | 'IFA' …, raw: the unreduced result,
  //   sisters: [term, term], inner, v: the abstraction's body and variable, type,
  //   traces: the types of the indices }
  function diagnose(set, answer, wanted, step) {
    const s = step || {};
    let a, w;
    try { a = E.normalize(answer); w = E.normalize(wanted); } catch (e) { return null; }
    const same = (x, y) => { try { return E.equivACη(x, y); } catch (e) { return false; } };
    const show = (e) => { const t = E.toStr(e, 0, set && set.notation); return t.length > 44 ? t.slice(0, 42) + ' …' : t; };
    const named = (v) => quote(show(E.Sym(v)));   // a name as the page writes it: w0 is w in the H&K notation (S148)
    const say = (kind, msg) => ({ kind, msg });
    if (same(a, w)) return null;
    const isVar = (n) => !!set && set.typeEnv && set.typeEnv[n] !== undefined && !(set.constEnv && set.constEnv[n] !== undefined) || /^[a-z]\d*['’′]*$/i.test(n) && !(set && set.constEnv && set.constEnv[n] !== undefined);
    const above = s.rule === 'PM' ? 'the two predicates above' : 'the formula above';

    // --- a step left half done
    const raw = s.raw;
    if (s.rule !== 'PM' && s.rule !== 'PA' && raw && raw.t === 'app') {
      const fn = E.normalize(raw.fn), arg = E.normalize(raw.arg);
      if (same(a, fn)) return say('function', 'That is the function on its own. Apply it to its argument, ' + quote(show(arg)) + '.');
      if (same(a, arg)) return say('argument', 'That is the argument on its own. Put it into the function.');
      if (fn.t === 'lam') {
        if (E.freeVars(a).has(fn.v) && !E.freeVars(arg).has(fn.v) && same(a, fn.body)) return say('notput', named(fn.v) + ' is still there and nothing binds it. The argument, ' + quote(show(arg)) + ', goes in for it.');
        if (fn.body.t === 'lam') {
          const other = E.normalize(E.App(E.Lam(fn.body.v, fn.body.body), arg));
          if (same(a, E.Lam(fn.v, other)) || (E.freeVars(a).has(fn.v) && same(a, other))) return say('wronglambda', 'The argument has gone in for ' + named(fn.body.v) + '. It goes in for the variable of the outermost λ, ' + named(fn.v) + '.');
        }
      }
    }
    if (s.rule === 'PM' && s.sisters) {
      const [p, q] = s.sisters.map((x) => E.normalize(x));
      if (same(a, p) || same(a, q)) return say('onepredicate', 'That is one of the two predicates. Predicate Modification conjoins them both.');
      if (same(a, E.Bin('∧', p, q))) return say('nopredicate', 'A ∧ joins two formulas, and these are predicates. Apply both to one variable, and bind it with a λ in front.');
    }
    if (s.rule === 'PA' && s.inner && s.v) {
      const inner = E.normalize(s.inner);
      if (same(a, inner)) return say('noabstraction', 'The λ is missing. Predicate Abstraction puts one in front of the meaning above, binding ' + named(s.v) + '.');
      if (a.t === 'lam' && a.v !== s.v && E.freeVars(a.body).has(s.v) && same(a.body, inner)) return say('wrongabstraction', 'λ' + show(E.Sym(a.v)) + ' binds nothing in your answer. The variable to bind is ' + named(s.v) + '.');
    }
    for (const v of E.freeVars(a)) if (same(E.Lam(v, a), w)) return say('nolambda', 'Nothing binds ' + named(v) + ' in your answer. Put a λ in front for it.');
    if (a.t === 'lam' && !E.freeVars(a.body).has(a.v) && same(a.body, w)) return say('extralambda', 'λ' + show(E.Sym(a.v)) + ' binds nothing in your answer. A λ goes once its argument is put in.');
    if (w.t === 'def' && same(a, w.e)) return say('nocondition', 'The value is right. The condition under which it is defined is missing.');
    if (w.t === 'def' && a.t === 'def' && same(a.e, w.e)) {
      const c = diagnose(set, a.cond, w.cond, { rule: s.rule });
      return say('condition', 'The value is right. Check the condition under which it is defined.' + (c ? ' ' + c.msg : ''));
    }

    // --- one repair away
    const all = nodesOf(a), here = (x, t) => { const at = around(a, x.at); return at ? ' in ' + quote(show(at)) : t || ''; };
    for (const x of all) if (isApp(x.e) && isApp(x.e.fn) && x.at[x.at.length - 1] !== 'fn') {
      const args = []; let h = x.e;
      while (isApp(h)) { args.unshift(h.arg); h = h.fn; }
      const turned = (i, k) => args.map((y, m) => (m === i ? args[k] : m === k ? args[i] : y)).reduce((f, y) => E.App(f, y), h);
      for (let i = 0; i < args.length; i++) for (let k = i + 1; k < args.length; k++) if (!same(args[i], args[k]) && same(put(a, x.at, () => turned(i, k)), w)) {
        return say('swapped', quote(show(args[i])) + ' and ' + quote(show(args[k])) + ' are the wrong way round in ' + quote(show(x.e)) + '. Check which place each has in ' + above + '.');
      }
    }
    for (const x of all) if (x.e.t === 'bin' && x.e.op === '→' && same(put(a, x.at, (e) => E.Bin('→', e.r, e.l)), w)) return say('turned', 'The two sides of the → have changed places.');
    for (const x of all) if (x.e.t === 'bin' && '∧∨→↔'.includes(x.e.op)) for (const op of '∧∨→↔') if (op !== x.e.op && same(put(a, x.at, (e) => E.Bin(op, e.l, e.r)), w)) {
      if (s.rule === 'PM' && op === '∧' && x.at.join() === 'body') return say('connective', 'Predicate Modification joins the two predicates with ∧, and your answer has ' + x.e.op + '.');
      return say('connective', 'One connective is different. Compare the ' + x.e.op + ' in your answer with ' + above + '.');
    }
    for (const x of all) if (x.e.t === 'quant') for (const q of '∀∃ι') if (q !== x.e.q && same(put(a, x.at, (e) => E.Quant(q, e.v, e.body)), w)) return say('quantifier', 'One quantifier is different. Compare ' + x.e.q + show(E.Sym(x.e.v)) + ' in your answer with ' + above + '.');
    for (const x of all) if (x.e.t === 'not' && same(put(a, x.at, (e) => e.e), w)) return say('extranot', 'There is a ¬ in your answer that is not in ' + above + '.');
    for (const x of all) if ((x.e.t === 'bin' || x.e.t === 'quant' || x.e.t === 'app') && same(put(a, x.at, (e) => E.Not(e)), w)) return say('nonot', 'A ¬ is missing. Compare your answer with ' + above + '.');
    const names = [...new Set([...E.freeVars(w), ...E.freeVars(a)])];
    for (const x of all) if (x.e.t === 'sym') {
      const bound = x.env.indexOf(x.e.name) !== -1;
      for (const v of new Set(x.env)) if (v !== x.e.name && same(put(a, x.at, () => E.Sym(v)), w)) {
        return bound || isVar(x.e.name) ? say('variable', 'One variable is wrong: check ' + named(x.e.name) + here(x) + '.' + (bound ? '' : ' Nothing binds it.')) : say('name', named(x.e.name) + ' is in the wrong place' + here(x) + '.');
      }
      if (/^\d+$/.test(x.e.name)) continue;
      for (const n of names) if (n !== x.e.name && x.env.indexOf(n) === -1 && E.freeVars(w).has(n) && same(put(a, x.at, () => E.Sym(n)), w)) {
        if (!E.freeVars(w).has(x.e.name) && !bound && near(x.e.name, n)) return spelling(x.e.name, n);
        return say('name', (bound ? 'One variable is wrong: check ' : 'One name is wrong: check ') + named(x.e.name) + here(x) + '.');
      }
    }
    for (const x of all) if (x.e.t === 'bin' && '∧∨→'.includes(x.e.op)) for (const k of ['l', 'r']) if (same(put(a, x.at, (e) => e[k]), w)) return say('extrapart', quote(show(x.e[k === 'l' ? 'r' : 'l'])) + ' does not belong in the answer.');
    for (const x of nodesOf(w)) if (x.e.t === 'bin' && '∧∨→'.includes(x.e.op)) for (const k of ['l', 'r']) if (same(a, put(w, x.at, (e) => e[k]))) return say('missingpart', 'One part is missing. Compare your answer with ' + above + ', piece by piece.');

    // --- names, numbers of arguments, types
    const mine = [...E.freeVars(a)], keys = [...E.freeVars(w)];
    function spelling(n, k) {
      return n.toLowerCase() === k.toLowerCase() ? say('spelling', 'There is no ' + quote(n) + ' in ' + above + '. Capital and small letters differ: it has ' + quote(k) + '.')
        : say('spelling', 'There is no ' + quote(n) + ' in ' + above + '. Check the spelling of ' + quote(k) + '.');
    }
    const extra = mine.filter((n) => keys.indexOf(n) === -1);
    for (const n of extra) { const k = keys.find((x) => mine.indexOf(x) === -1 && near(n, x)); if (k && !/^\d+$/.test(n)) return spelling(n, k); }
    const strange = extra.find((n) => !isVar(n) && !/^\d+$/.test(n) && !(raw && E.freeVars(raw).has(n)));
    if (strange) return say('unknown', 'There is no ' + quote(strange) + ' in ' + above + '.');
    const counts = (t) => { const out = {}; nodesOf(t).forEach((x) => { if (x.at.length && x.at[x.at.length - 1] === 'fn') return; const { h, n } = headOf(x.e); if (h.t === 'sym' && x.env.indexOf(h.name) === -1) (out[h.name] = out[h.name] || new Set()).add(n); }); return out; };
    const mineN = counts(a), keyN = counts(w);
    for (const n in mineN) if (keyN[n] && keyN[n].size === 1 && Math.max(...keyN[n]) > 1) for (const k of mineN[n]) if (k > 0 && !keyN[n].has(k)) {
      const need = [...keyN[n]][0]; return say('arguments', quote(n) + ' takes ' + (['', 'one argument', 'two arguments', 'three arguments'][need] || need + ' arguments') + ', and it has ' + (['', 'one', 'two', 'three'][k] || k) + ' in your answer.');
    }
    const loose = extra.find((n) => isVar(n));
    if (loose) return say('unbound', 'Nothing binds ' + named(loose) + ' in your answer.');
    const t = s.type != null ? typeOf(set, a, w, s.type, s.traces) : null;
    if (t && t.clash) return say('clash', 'The types do not fit together inside your answer. Check what each predicate is applied to.');
    if (t && t.type != null && !E.typeEqual(t.type, s.type)) return say('type', 'Your answer has type ' + E.typeToStr(t.type) + ', and this node has type ' + E.typeToStr(s.type) + '.');
    return null;
  }
  // The type of an answer: { type } or { clash: true }. A constant has the type it
  // has in the right answer `w`. null, and nothing is said, where that is no
  // sure ground: `w` itself does not come out at `type`, or the answer binds a
  // letter that has no declared type. `traces`: { index: type } for x₁, x₂ …
  function typeOf(set, a, w, type, traces) {
    const env = Object.assign({}, set.typeEnv), opts = F.isLC(set) ? { lc: true } : undefined;
    for (const x of nodesOf(a).concat(nodesOf(w))) { const m = /^[xwp](\d+)$/.exec(x.e.v || (x.e.t === 'sym' && x.e.name) || ''), ty = m && ((traces && traces[m[1]]) || 'e'); if (m && env[m[0]] === undefined && F.indexVar(set, m[1], ty) === m[0]) env[m[0]] = ty; }
    if (nodesOf(a).some((x) => x.e.v && env[x.e.v] === undefined)) return null;
    try {
      for (const c of E.freeVars(w)) if (env[c] === undefined) env[c] = F.inferType(E.Lam(c, w), env, opts).from;
      if (!E.typeEqual(F.inferType(w, env, opts), type)) return null;
    } catch (e) { return null; }
    try { return { type: F.inferType(a, env, opts) }; } catch (e) { return { clash: true }; }
  }

  // S137: a derivation that is finished and means something none of the targets
  // does. The line said to check a type shift whatever the worksheet had; it now
  // names what the worksheet allows that gives another meaning, and a pronoun or
  // trace left free, which is the usual reason where a binder had to be raised.
  // `targets` are the exercise's own strings.
  function unmatched(set, term, targets, allow) {
    const lead = 'That is a complete derivation, but the result doesn\u2019t match the intended meaning. ';
    const a = allow || {}, shifts = Object.keys(a.shift || {}).some((k) => a.shift[k]);
    let free = null;
    try {
      const wanted = new Set();
      for (const str of targets || []) { const t = F.readTarget(set, str).term; if (t) E.freeVars(t).forEach((v) => wanted.add(v)); }
      E.freeVars(term).forEach((v) => { if (!free && (/^[xwp]\d+$/.test(v) || (set && set.idiom && set.typeEnv && set.typeEnv[v] !== undefined && (set.constEnv || {})[v] === undefined)) && v !== 'w0' && !wanted.has(v)) free = v; });
    } catch (e) { free = null; }
    if (free) {
      const name = free.replace(/\d/g, (d) => '\u2080\u2081\u2082\u2083\u2084\u2085\u2086\u2087\u2088\u2089'[d]);
      return lead + '\u201c' + name + '\u201d is free in it: nothing binds it.' + (a.qr ? ' A phrase raised above it would.' : '');
    }
    if (a.qr && shifts) return lead + 'Another derivation gives it: look at which phrase is raised and where it lands, and at which node is shifted.';
    if (a.qr) return lead + 'Another derivation gives it: look at which phrase is raised, and where it lands.';
    if (shifts) return lead + 'Check which element you applied the type shift to.';
    return lead + 'One of the steps below the root can be done another way.';
  }

  window.ComposeFeedback = { unreadable, tidy, diagnose, typeOf, unmatched, GENERAL };
})();
