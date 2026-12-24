/* Copied unchanged from Vrier/compose compose/lcformat.js at commit ecd5309 (COMPOSE v1.5.0),
   for the homepage demo (compose/demo.html). To refresh: copy the file again. */
/* ===========================================================================
   COMPOSE — file-format loader, type inference, derivation solver
   Parses the authentic .lbd/.txt exercise format (declarations, `define`,
   `use rule`, `exercise …`, labeled-bracket trees) into playable problem sets,
   infers types by unification, and computes node meanings for FA / PM / NN /
   Predicate (λ) Abstraction.  Exposed as window.LCFormat.
   A worksheet with "idiom": "aps" (S86) is solved by the rules of translation
   of Altshuler, Parsons & Schwarzschild 2019 instead; see "the aps idiom".
   ========================================================================= */
(function () {
  'use strict';
  // Engine resolution (W13f): browser → window.LC; Node/PocketBase require →
  // sibling module. The require branch is never evaluated in browsers.
  const E = (typeof window !== 'undefined') ? window.LC : (typeof require === 'function' ? require : module.require)('./engine.js');

  /* ---- list / range expansion: "a-o", "x-z", bare tokens ---------------- */
  function expandList(str) {
    const out = [];
    for (const tok of str.trim().split(/\s+/)) {
      if (!tok) continue;
      const m = tok.match(/^([A-Za-z])-([A-Za-z])$/);
      if (m) { for (let c = m[1].charCodeAt(0); c <= m[2].charCodeAt(0); c++) out.push(String.fromCharCode(c)); }
      else out.push(tok);
    }
    return out;
  }

  /* ---- type variables + unification ------------------------------------- */
  let _tvc = 0;
  const fresh = () => ({ tv: ++_tvc });
  // S91: a type variable that stands for a declared or displayed polymorphic
  // type ('a, or α on a chip). It unifies like any other, but survives
  // grounding, so polymorphism outlives composition (the Lambda Calculator's
  // "Polymorphism"); an ordinary variable left over still grounds to t.
  const freshKeep = () => ({ tv: ++_tvc, keep: true });
  const isProd = (t) => t && typeof t === 'object' && t.prod;
  const isFun = (t) => t && typeof t === 'object' && t.from !== undefined;
  const isTv = (t) => t && typeof t === 'object' && t.tv !== undefined;

  function walk(t, sub) {
    if (isTv(t)) return sub[t.tv] ? walk(sub[t.tv], sub) : t;
    if (typeof t === 'string') return t;
    if (isProd(t)) return { prod: [walk(t.prod[0], sub), walk(t.prod[1], sub)] };
    if (isFun(t)) return { from: walk(t.from, sub), to: walk(t.to, sub) };
    return t;
  }
  function occurs(id, t, sub) {
    t = walk(t, sub);
    if (isTv(t)) return t.tv === id;
    if (typeof t === 'string') return false;
    if (isProd(t)) return occurs(id, t.prod[0], sub) || occurs(id, t.prod[1], sub);
    if (isFun(t)) return occurs(id, t.from, sub) || occurs(id, t.to, sub);
    return false;
  }
  function unify(a, b, sub) {
    a = walk(a, sub); b = walk(b, sub);
    if (isTv(a)) { if (isTv(b) && b.tv === a.tv) return true; if (isTv(b) && a.keep && !b.keep) { sub[b.tv] = a; return true; } if (occurs(a.tv, b, sub)) return false; sub[a.tv] = b; return true; }
    if (isTv(b)) { if (occurs(b.tv, a, sub)) return false; sub[b.tv] = a; return true; }
    if (typeof a === 'string' || typeof b === 'string') return a === b;
    if (isProd(a) && isProd(b)) return unify(a.prod[0], b.prod[0], sub) && unify(a.prod[1], b.prod[1], sub);
    if (isFun(a) && isFun(b)) return unify(a.from, b.from, sub) && unify(a.to, b.to, sub);
    return false;
  }

  /* ---- type inference over a term --------------------------------------- */
  // typeEnv: declared variable/constant letter → type (no products)
  // opts.lc (S91, Lambda Calculator files): a bound variable with no declared
  // type is polymorphic, where elsewhere it grounds to t with the rest.
  function inferType(term, typeEnv, opts) {
    const sub = {};
    const predEnv = {};
    const lc = !!(opts && opts.lc);
    // a declared or annotated type with variables ('a): one fresh variable per
    // name within this term, kept through grounding
    const instMap = {};
    const inst = (t) => {
      if (t == null || typeof t === 'string') return t;
      if (t.var) return instMap[t.var] || (instMap[t.var] = freshKeep());
      if (isProd(t)) return { prod: [inst(t.prod[0]), inst(t.prod[1])] };
      if (isFun(t)) return { from: inst(t.from), to: inst(t.to) };
      return t;
    };
    const boundType = (t) => (t.vt ? inst(t.vt) : typeEnv[t.v] !== undefined ? inst(typeEnv[t.v]) : (lc ? freshKeep() : fresh()));
    function infer(t, ctx) {
      switch (t.t) {
        case 'sym': {
          const n = t.name;
          if (/^\d+$/.test(n)) return 'n';            // numeric literal — type n (number)
          if (E.slQuantLabel(n) !== undefined) {      // SL quantifier symbol (S86): ⟨⟨e,t⟩,⟨⟨e,t⟩,t⟩⟩
            // SL has one sort, and events and states are entities in this
            // family, so a quantifier ranges over e. A type variable here
            // stayed unresolved at a bare leaf and printed as ⟨⟨t,t⟩,…⟩.
            return { from: { from: 'e', to: 't' }, to: { from: { from: 'e', to: 't' }, to: 't' } };
          }
          if (ctx[n] !== undefined) return ctx[n];
          if (t.ty) return inst(t.ty);                // LC: x_e, X_<e,t>
          if (typeEnv[n] !== undefined) return inst(typeEnv[n]);
          if (n === '∅') return { from: freshKeep(), to: 't' };   // the empty set, of any sort
          if (predEnv[n] !== undefined) return predEnv[n];
          return (predEnv[n] = fresh());
        }
        case 'lam': {
          const vt = boundType(t);
          const bt = infer(t.body, Object.assign({}, ctx, { [t.v]: vt }));
          return { from: vt, to: bt };
        }
        case 'app': {
          const tf = infer(t.fn, ctx), ta = infer(t.arg, ctx), r = fresh();
          if (!unify(tf, { from: ta, to: r }, sub)) throw new Error('type mismatch: applying ' + E.typeToStr(walk(tf, sub)));
          return r;
        }
        case 'not': { const e = infer(t.e, ctx); if (!unify(e, 't', sub)) throw new Error('¬ on non-truth type'); return 't'; }
        case 'partial': { const e = infer(t.e, ctx); if (!unify(e, 't', sub)) throw new Error('∂ expects a formula (type t)'); return 't'; }
        case 'gsum': {
          // Generalized sum ⊕π (Ch.10 theSUM): ⟨σ,t⟩ → σ, sort-polymorphic — the
          // sum of a predicate's satisfiers lives in the predicate's own sort.
          const inner = walk(infer(t.e, ctx), sub); const s = fresh();
          if (!unify(inner, { from: s, to: 't' }, sub)) throw new Error('⊕ (generalized sum) expects a predicate ⟨σ,t⟩');
          return walk(s, sub);
        }
        case 'card': {
          // Cardinality |·| (Ch.10): a predicate ⟨σ,t⟩ → n (number of satisfiers)
          // or an individual → n (number of atomic parts). Result type n. The
          // operand's sort is left free (grounded with the rest of the corpus),
          // so |x| composes wherever an individual or plural sits.
          const inner = walk(infer(t.e, ctx), sub);
          if (isFun(inner)) {
            const s = fresh();
            if (!unify(inner, { from: s, to: 't' }, sub)) throw new Error('|·| expects a predicate ⟨σ,t⟩ or an individual');
          }
          return 'n';
        }
        case 'star': {
          // Closure operator ∗ (Ch.10 plurals, Ch.11 events). Sort-polymorphic AND
          // arity-general: ∗ maps a type to itself for either
          //   • a predicate   ⟨σ,t⟩        → ⟨σ,t⟩        (plural closure, e.g. ∗dog)
          //   • a relation    ⟨σ,⟨σ,t⟩⟩   → ⟨σ,⟨σ,t⟩⟩   (cumulative closure, e.g. ∗carry)
          // σ is any atomic sort (individuals e, events v, times i, …), found by
          // unification rather than hardcoded — so ∗ generalises across domains.
          const inner = walk(infer(t.e, ctx), sub);
          // Relational closure: the operand is already known to be a relation.
          if (isFun(inner) && isFun(inner.to)) {
            const s = fresh();
            if (!unify(inner, { from: s, to: { from: s, to: 't' } }, sub))
              throw new Error('∗ on a relation expects ⟨σ,⟨σ,t⟩⟩ with one matching sort');
            return walk(inner, sub);
          }
          // Predicate closure (default; also constrains an unresolved operand to ⟨σ,t⟩).
          const s = fresh();
          if (!unify(inner, { from: s, to: 't' }, sub))
            throw new Error('∗ expects a predicate ⟨σ,t⟩ or a relation ⟨σ,⟨σ,t⟩⟩');
          return walk({ from: s, to: 't' }, sub);
        }
        case 'bin': {
          const l = infer(t.l, ctx), r = infer(t.r, ctx);
          if (t.op === '=' || t.op === '≠') { if (!unify(l, r, sub)) throw new Error('= on mismatched types'); return 't'; }
          if (t.op === '<' || t.op === '>' || t.op === '≥') {
            // ordered comparison: times (i) or numbers (n) — operands share one ordered sort
            const s = fresh();
            if (!unify(l, s, sub) || !unify(r, s, sub)) throw new Error(t.op + ' expects two terms of one ordered sort');
            const rs = walk(s, sub);
            if (rs !== 'i' && rs !== 'n' && !isTv(rs)) throw new Error(t.op + ' expects times (i) or numbers (n)');
            return 't';
          }
          if (t.op === '⊆') {
            // temporal inclusion: two times (type i); S91, also the inclusion of
            // one set ⟨σ,t⟩ in another (Lambda Calculator files)
            const s2 = fresh();
            if (!unify(l, s2, sub) || !unify(r, s2, sub)) throw new Error('⊆ expects two terms of one type');
            const rs = walk(s2, sub);
            if (isTv(rs)) { unify(rs, 'i', sub); return 't'; }
            if (rs !== 'i' && !(isFun(rs) && walk(rs.to, sub) === 't') && !(isFun(rs) && isTv(walk(rs.to, sub)) && unify(rs.to, 't', sub)))
              throw new Error('⊆ expects two times (type i) or two sets');
            return 't';
          }
          if (t.op === '⊊' || t.op === '⊄' || t.op === '⊇' || t.op === '⊋' || t.op === '⊅') {
            // S91: the other set relations, between two sets ⟨σ,t⟩ of one sort
            const cs = fresh();
            if (!unify(l, { from: cs, to: 't' }, sub) || !unify(r, { from: cs, to: 't' }, sub)) throw new Error(t.op + ' relates two sets of one sort');
            return 't';
          }
          if (t.op === '∩' || t.op === '∪') {
            // S91: intersection and union of two sets ⟨σ,t⟩ of one sort
            const cs = fresh();
            if (!unify(l, { from: cs, to: 't' }, sub) || !unify(r, { from: cs, to: 't' }, sub)) throw new Error(t.op + ' joins two sets of one sort');
            return walk({ from: cs, to: 't' }, sub);
          }
          if (t.op === '·') {
            // S91: multiplication of two numbers (Lambda Calculator files, k*|P|)
            if (!unify(l, 'n', sub) || !unify(r, 'n', sub)) throw new Error('multiplication expects two numbers (type n)');
            return 'n';
          }
          if (t.op === '≤') {
            // mereological parthood (Ch.10), sort-polymorphic: σ × σ → t for one
            // atomic sort σ — individuals (e), events (v), times (i), …
            const s = fresh();
            if (!unify(l, s, sub) || !unify(r, s, sub)) throw new Error('≤ expects two terms of one sort');
            if (isFun(walk(s, sub))) throw new Error('≤ expects atomic terms, not functions');
            return 't';
          }
          if (t.op === '⊕') {
            // mereological sum (Ch.10), sort-polymorphic: σ × σ → σ — the sum lives
            // in the same sort as its parts (individual sums, event sums, …).
            const s = fresh();
            if (!unify(l, s, sub) || !unify(r, s, sub)) throw new Error('⊕ expects two terms of one sort');
            const rs = walk(s, sub);
            if (isFun(rs)) throw new Error('⊕ expects atomic terms, not functions');
            return rs;
          }
          if (t.op === '⊓') {
            // SL predicate conjunction (S86): ⟨σ,t⟩ × ⟨σ,t⟩ → ⟨σ,t⟩
            const cs = fresh();
            if (!unify(l, { from: cs, to: 't' }, sub) || !unify(r, { from: cs, to: 't' }, sub)) throw new Error('⊓ joins two one-place predicates of one sort');
            return walk({ from: cs, to: 't' }, sub);
          }
          if (!unify(l, 't', sub) || !unify(r, 't', sub)) throw new Error(t.op + ' on non-truth type'); return 't';
        }
        case 'quant': {
          const vt = boundType(t);
          const b = infer(t.body, Object.assign({}, ctx, { [t.v]: vt }));
          if (!unify(b, 't', sub)) throw new Error(t.q + ' body must be a truth value');
          return t.q === 'ι' ? vt : 't';
        }
      }
      throw new Error('cannot type node');
    }
    const raw = infer(term, {});
    return prettify(groundT(walk(raw, sub)), {});
  }
  // remaining unconstrained type variables in this corpus are always the
  // result of an atomic predication → default them to truth-type t.
  function groundT(t) {
    if (isTv(t)) return t.keep ? t : 't';
    if (typeof t === 'string') return t;
    if (isProd(t)) return { prod: [groundT(t.prod[0]), groundT(t.prod[1])] };
    if (isFun(t)) return { from: groundT(t.from), to: groundT(t.to) };
    return t;
  }
  // turn remaining {tv} into stable greek display vars {var:'a'/'b'/…}
  function prettify(t, map) {
    if (t == null) return t;
    if (isTv(t)) { if (!map[t.tv]) map[t.tv] = String.fromCharCode(97 + Object.keys(map).length); return { var: map[t.tv] }; }
    if (typeof t === 'string') return t;
    if (isProd(t)) return { prod: [prettify(t.prod[0], map), prettify(t.prod[1], map)] };
    if (isFun(t)) return { from: prettify(t.from, map), to: prettify(t.to, map) };
    return t;
  }
  // strip display vars back to fresh tvs (so two lexical items don't share α);
  // S91: kept through grounding, so a polymorphic result stays polymorphic
  function refreshVars(t, map) {
    if (t == null) return t;
    if (typeof t === 'string') return t;
    if (t.var) { if (!map[t.var]) map[t.var] = freshKeep(); return map[t.var]; }
    if (isProd(t)) return { prod: [refreshVars(t.prod[0], map), refreshVars(t.prod[1], map)] };
    if (isFun(t)) return { from: refreshVars(t.from, map), to: refreshVars(t.to, map) };
    return t;
  }


  function pmVar(l, r, domainType) {
    // prefer the bound variable from the input lambda terms, matching their convention.
    // event predicates (domain = 'v') use 'e'; entities use 'x'.
    if (l.term && l.term.t === 'lam') return l.term.v;
    if (r.term && r.term.t === 'lam') return r.term.v;
    const dom = typeof domainType === 'string' ? domainType : (domainType && domainType.var ? domainType.var : '');
    if (dom === 'v' || dom === 's') return 'e';
    return 'x';
  }

  /* ---- composition rules (work on concrete/poly types) ------------------ */
  const norm = (term) => E.normalize(term);
  // W13e: composition results carry incomplete:true when the β-reducer's step
  // cap tripped, so callers can grade a runaway term as an error, not junk.
  const normInfo = (term) => E.normalizeInfo(term);
  // Shared composition attempts — the single source of truth for FA / PM / IFA
  // matching + term building. Each returns {term,type,raw[,order]} or null.
  // Used by both applicable() (auto-solver) and candidateRules() (interactive UI).
  function tryFA(l, r) {
    for (const [f, a, order] of [[l, r, 'lr'], [r, l, 'rl']]) {
      const sub = {}; const ft = refreshVars(f.type, {});
      if (isFun(ft) && unify(ft.from, refreshVars(a.type, {}), sub)) {
        const raw = E.App(f.term, a.term);
        const ni = normInfo(raw);
        const out = { term: ni.term, type: cleanType(walk(ft.to, sub)), raw, order };
        if (!ni.complete) out.incomplete = true;
        return out;
      }
    }
    return null;
  }
  function tryPM(l, r) {
    const sub = {};
    const lt = refreshVars(l.type, {}), rt = refreshVars(r.type, {});
    if (isFun(lt) && isFun(rt) && unify(lt.to, 't', sub) && unify(rt.to, 't', sub) && unify(lt.from, rt.from, sub)) {
      const v = pmVar(l, r, walk(lt.from, sub));
      const raw = E.Lam(v, E.Bin('∧', E.App(l.term, E.Sym(v)), E.App(r.term, E.Sym(v))));
      const ni = normInfo(raw);
      const out = { term: ni.term, type: cleanType({ from: walk(lt.from, sub), to: 't' }), raw };
      if (!ni.complete) out.incomplete = true;
      return out;
    }
    return null;
  }
  function tryIFA(l, r) {
    for (const [f, a] of [[l, r], [r, l]]) {
      const sub = {}; const ft = refreshVars(f.type, {});
      if (isFun(ft) && isFun(ft.from) && ft.from.from === 's' && unify(ft.from.to, refreshVars(a.type, {}), sub)) {
        const raw = E.App(f.term, E.Lam('w0', a.term));
        const ni = normInfo(raw);
        const out = { term: ni.term, type: cleanType(walk(ft.to, sub)), raw };
        if (!ni.complete) out.incomplete = true;
        return out;
      }
    }
    return null;
  }
  // S91: Function Composition, the Lambda Calculator's `use rule function
  // composition` (offered only on a worksheet that asks for it): sisters of
  // types ⟨β,γ⟩ and ⟨α,β⟩ give λx.f(g(x)) of type ⟨α,γ⟩.
  function tryFC(l, r) {
    for (const [f, g, order] of [[l, r, 'lr'], [r, l, 'rl']]) {
      const sub = {}; const ft = refreshVars(f.type, {}), gt = refreshVars(g.type, {});
      if (isFun(ft) && isFun(gt) && unify(ft.from, gt.to, sub)) {
        const v = 'x';
        const avoid = new Set([...E.freeVars(f.term), ...E.freeVars(g.term)]);
        let vn = v, k = 0; while (avoid.has(vn)) vn = v + (++k);
        const raw = E.Lam(vn, E.App(f.term, E.App(g.term, E.Sym(vn))));
        const ni = normInfo(raw);
        const out = { term: ni.term, type: cleanType({ from: walk(gt.from, sub), to: walk(ft.to, sub) }), raw, order };
        if (!ni.complete) out.incomplete = true;
        return out;
      }
    }
    return null;
  }
  /* ---- what each rule says (S154) ----------------------------------------
     One wording for each rule, in our own words, wherever the rule is stated:
     the rule chooser, the Rules tab, the card on a node and the table in Help.
     `line` states the rule in a sentence that stands on its own, and `more`
     says what the node then means. The chooser and the instructor's list show
     the line; the Rules tab, the card and Help show both. `[[words|key]]` is a
     link to a term's definition (cards.js). The reason a rule is refused, and
     how a rule is used in the app, are other texts.
     To do (PLAN.md §14 D2): the worksheet's textbook's own statement of the
     rule, quoted with a § pointer, beside or in place of ours. */
  const RULE_SAYS = {
    fa: { name: 'Function Application', abbr: 'FA',
      line: 'One sister is a [[function]] of type ⟨σ,τ⟩ and the other is its [[argument]], of type σ.',
      more: 'The node means the function applied to the argument, [[β-reduced|beta]], and has type τ.' },
    pm: { name: 'Predicate Modification', abbr: 'PM',
      line: 'Both sisters are [[predicates|predicate]] of one type ⟨σ,t⟩.',
      more: 'The node means their conjunction, λx[P(x) ∧ Q(x)], of the same type.' },
    nn: { name: 'Non-branching Node', abbr: 'NN',
      line: 'A node with one daughter means what its daughter means.',
      more: '' },
    pa: { name: 'Predicate Abstraction', abbr: 'PA',
      line: 'One daughter is an [[index]], and the node [[binds|bind]] the variable of that index in the other daughter.',
      more: 'The node means λxₙ followed by the meaning of the other daughter, a [[predicate]].' },
    ifa: { name: 'Intensional Function Application', abbr: 'IFA',
      line: 'One sister is a [[function]] that takes an [[intension]], of type ⟨⟨s,σ⟩,τ⟩, and the other has type σ.',
      more: 'The other sister’s meaning is made an intension, λw followed by that meaning, and the function applies to it. The node has type τ (Heim & Kratzer 1998, §12.3).' },
    efa: { name: 'Extensionalizing Function Application', abbr: 'EFA',
      line: 'One sister is the [[intension]] of a [[function]], of [[type]] ⟨s,⟨σ,τ⟩⟩, and the other has type σ.',
      more: 'The function’s value at the world of evaluation applies to the other sister. The node has type τ.' },
    fc: { name: 'Function Composition', abbr: 'FC',
      line: 'Both sisters are [[functions|function]], of types ⟨β,γ⟩ and ⟨α,β⟩.',
      more: 'The node means λx.f(g(x)), of type ⟨α,γ⟩.' },
    qr: { name: 'Quantifier Raising', abbr: 'QR',
      line: 'Moves a quantifier phrase to a clause above it.',
      more: 'The phrase leaves a [[trace]], and an [[index]] with the number of the trace stands beside the clause.' },
  };
  const plainSay = (t) => String(t).replace(/\[\[([^\]|]+)(?:\|[^\]]+)?\]\]/g, '$1');
  // with its links, for what can follow them (a card, Help)
  const ruleSays = (key) => { const r = RULE_SAYS[key]; return r ? r.line + (r.more ? ' ' + r.more : '') : ''; };
  // as plain text: the sentence that states the rule, and the whole of it
  const ruleLine = (key) => (RULE_SAYS[key] ? plainSay(RULE_SAYS[key].line) : '');
  const ruleText = (key) => plainSay(ruleSays(key));
  const ruleHead = (key) => ({ key, name: RULE_SAYS[key].name, abbr: RULE_SAYS[key].abbr, desc: ruleLine(key) });
  const FC_RULE = ruleHead('fc');
  function candidateFC(children) {
    const twoTyped = children.length === 2 && children[0] && children[1] && children[0].type != null && children[1].type != null;
    const fc = twoTyped ? tryFC(children[0], children[1]) : null;
    if (fc) return Object.assign({}, FC_RULE, { ok: true, result: { term: fc.term, type: fc.type, raw: fc.raw }, raw: fc.raw });
    return Object.assign({}, FC_RULE, { ok: false, reason: twoTyped
      ? 'Function Composition needs one sister of type ⟨β,γ⟩ and the other of type ⟨α,β⟩.'
      : 'Function Composition combines exactly two sisters; this node has ' + children.length + '.' });
  }
  // S148: Extensionalizing Function Application (von Fintel & Heim, Intensional
  // Semantics, §4.2.3), offered only on a worksheet that asks for it: a sister of
  // type ⟨s,⟨σ,τ⟩⟩ is applied to the world of evaluation and then to the other,
  // of type σ. It undoes an intension where IFA makes one.
  function tryEFA(l, r) {
    for (const [f, a, order] of [[l, r, 'lr'], [r, l, 'rl']]) {
      const sub = {}; const ft = refreshVars(f.type, {});
      if (isFun(ft) && ft.from === 's' && isFun(ft.to) && unify(ft.to.from, refreshVars(a.type, {}), sub)) {
        const raw = E.App(E.App(f.term, E.Sym('w0')), a.term);
        const ni = normInfo(raw);
        const out = { term: ni.term, type: cleanType(walk(ft.to.to, sub)), raw, order };
        if (!ni.complete) out.incomplete = true;
        return out;
      }
    }
    return null;
  }
  const EFA_RULE = ruleHead('efa');
  function candidateEFA(children) {
    const twoTyped = children.length === 2 && children[0] && children[1] && children[0].type != null && children[1].type != null;
    const x = twoTyped ? tryEFA(children[0], children[1]) : null;
    if (x) return Object.assign({}, EFA_RULE, { ok: true, result: { term: x.term, type: x.type, raw: x.raw }, raw: x.raw });
    return Object.assign({}, EFA_RULE, { ok: false, reason: twoTyped
      ? 'EFA requires one sister of type ⟨s,⟨σ,τ⟩⟩ and the other of type σ. Sisters here are type ' + children.map((c) => E.typeToStr(c.type)).join(' and ') + '.'
      : 'EFA combines exactly two sisters; this node has ' + children.length + '.' });
  }
  // Auto-solver: only the rule(s) that actually fire. IFA is tried only when FA
  // does not apply (intensional repair).
  function applicable(children, opts) {
    // children: [{term,type}]  → list of {key,name,abbr,desc,result:{term,type}}
    const out = [];
    if (children.length === 1) {
      out.push(Object.assign(ruleHead('nn'), {
        raw: children[0].term,
        result: { term: children[0].term, type: children[0].type } }));
      return out;
    }
    if (children.length !== 2) return out;
    const [l, r] = children;
    if (!l || !r || l.type == null || r.type == null) return out;
    const fa = tryFA(l, r);
    if (fa) out.push(Object.assign(ruleHead('fa'), { order: fa.order,
      incomplete: fa.incomplete,
      raw: fa.raw, result: { term: fa.term, type: fa.type } }));
    const pm = tryPM(l, r);
    if (pm) out.push(Object.assign(ruleHead('pm'), {
      raw: pm.raw, result: { term: pm.term, type: pm.type } }));
    if (!fa) {
      const ifa = tryIFA(l, r);
      if (ifa) out.push(Object.assign(ruleHead('ifa'), {
        raw: ifa.raw, result: { term: ifa.term, type: ifa.type } }));
    }
    if (opts && opts.efa && !out.length) {
      const x = tryEFA(l, r);
      if (x) out.push(Object.assign({}, EFA_RULE, { order: x.order, incomplete: x.incomplete, raw: x.raw, result: { term: x.term, type: x.type } }));
    }
    if (opts && opts.fc && !out.length) {
      const fc = tryFC(l, r);
      if (fc) out.push(Object.assign({}, FC_RULE, { order: fc.order, raw: fc.raw, result: { term: fc.term, type: fc.type } }));
    }
    return out;
  }
  function cleanType(t) { return prettify(groundT(t), {}); }

  /* ---- type-shifting operators ------------------------------------------ */
  // Each operator is a closed λ-term applied to a node's meaning. `input` is
  // the type the node must have for the operator to apply; we β-normalize the
  // application and re-infer the result type.
  // Checks if type contains event domain 'v' anywhere
  function hasEventType(t) {
    if (t === 'v') return true;
    if (!t || typeof t !== 'object') return false;
    return hasEventType(t.from) || hasEventType(t.to);
  }

  const SHIFTERS = [
    { key: 'lift',  name: 'Lift',        group: 'NP type-shifting', input: 'e',          output: '<<e,t>,t>', term: 'Lx.LP.P(x)',           desc: 'Lift e → ⟨⟨e,t⟩,t⟩: an individual becomes the set of its properties (Partee 1986).' },
    { key: 'ident', name: 'Ident',       group: 'NP type-shifting', input: 'e',          output: '<e,t>',      term: 'Lx.Ly.(y=x)',          desc: 'Ident e → ⟨e,t⟩: an individual becomes the property of being identical to it (Partee 1986).' },
    { key: 'iota',  name: 'Iota (the)', group: 'NP type-shifting', input: '<e,t>',       output: 'e',          term: 'LP.Iz.P(z)',            desc: 'Iota ⟨e,t⟩ → e: a predicate becomes the unique individual satisfying it (Partee 1986).' },
    { key: 'aop',   name: 'A',           group: 'NP type-shifting', input: '<e,t>',       output: '<<e,t>,t>', term: 'LP.LQ.Ez[P(z) & Q(z)]', desc: 'A ⟨e,t⟩ → ⟨⟨e,t⟩,t⟩: a predicate becomes an existential generalized quantifier (Partee 1986).' },
    { key: 'be',    name: 'BE',           group: 'NP type-shifting', input: '<<e,t>,t>',  output: '<e,t>',      term: 'LT.Lx.T(Ly.(y=x))',    desc: 'BE ⟨⟨e,t⟩,t⟩ → ⟨e,t⟩: a generalized quantifier becomes a predicate; inverse of Lift (Partee 1986).' },
    { key: 'lower', name: 'Lower',       group: 'NP type-shifting', input: '<<e,t>,t>',  output: 'e',          term: 'LT.Iz.T(Ly.(z=y))',    desc: 'Lower ⟨⟨e,t⟩,t⟩ → e: a principal generalized quantifier collapses back to an individual (Partee 1986).' },
    { key: 'mod',   name: 'MOD',         group: 'Adjectives', input: '<e,t>',        output: '<<e,t>,<e,t>>', term: 'LF[LG[Lx[F(x) & G(x)]]]',
      desc: 'MOD ⟨e,t⟩ → ⟨⟨e,t⟩,⟨e,t⟩⟩: a predicative adjective becomes an attributive modifier that conjoins with a noun (Coppock & Champollion 2022).' },
    { key: 'modpred', name: 'PRED (modifiers)', group: 'Adjectives', input: '<<e,t>,<e,t>>', output: '<e,t>', term: 'LM[M(Lz.(z=z))]',
      desc: 'PRED (modifiers) ⟨⟨e,t⟩,⟨e,t⟩⟩ → ⟨e,t⟩: a modifier becomes a predicate, applied to the trivial property λz.z=z; inverse of MOD (Coppock & Champollion 2022).' },
    { key: 'ec-e', name: 'EC (individuals)', group: 'Closure',
      matchFun: (t) => isFun(t) && t.from === 'e',
      computeOutput: (t) => t.to,
      term: 'LP.Ex.P(x)',
      desc: 'EC over individuals ⟨e,σ⟩ → σ: existentially binds the individual argument, λP.∃x.P(x) (Coppock & Champollion 2022).' },
    { key: 'ec-v', name: 'EC (events)', group: 'Closure',
      matchFun: (t) => isFun(t) && t.from === 'v' && endsIn(t) !== 'e',      // not a θ-head (S155)
      computeOutput: (t) => t.to,
      term: 'LP.Ee.P(e)',
      desc: 'EC over events ⟨v,σ⟩ → σ: existentially binds the event argument, λP.∃e.P(e) (Davidson 1967; Coppock & Champollion 2022).' },
    { key: 'ec-i', name: 'EC (times)', group: 'Closure',
      matchFun: (t) => isFun(t) && t.from === 'i',
      computeOutput: (t) => t.to,
      term: 'LP.Et.P(t)',
      desc: 'EC over times ⟨i,σ⟩ → σ: existentially binds the time argument, λP.∃t.P(t) (Coppock & Champollion 2022, §12).' },
    { key: 'ec',   name: 'EC (polymorphic)', group: 'Closure',
      matchFun: (t) => isFun(t) && typeof t.from === 'string' && t.from !== 't' && !(t.from === 'v' && endsIn(t) === 'e'),
      computeOutput: (t) => t.to,
      computeTerm: (t) => t.from === 'i' ? 'LP.Et.P(t)' : (t.from === 'v' ? 'LP.Ee.P(e)' : 'LP.Ex.P(x)'),
      term: 'LP.Ex.P(x)',
      desc: 'Polymorphic EC ⟨τ,σ⟩ → σ for any atomic domain τ (individuals e, events v, times i, …): existentially binds the argument, λP.∃x.P(x) (Coppock & Champollion 2022).' },
    { key: 'qc', name: 'Quantifier Closure', group: 'Closure',
      // Closes a continuized event quantifier ⟨⟨v,t⟩,t⟩ → t (Champollion's approach, §11.4).
      matchFun: (t) => isFun(t) && isFun(t.from) && t.from.from === 'v' && t.from.to === 't' && t.to === 't',
      computeOutput: () => 't',
      term: 'LV.V(Le.⊤)',
      desc: 'Quantifier Closure ⟨⟨v,t⟩,t⟩ → t: closes a continuized event quantifier by feeding it the trivial continuation λe.⊤ — the set of all events (Champollion 2014).' },
    { key: 'raiseO', name: 'RaiseO', group: 'Argument raising',
      matchFun: (t) => isFun(t) && isFun(t.to) && t.from === 'e' && (t.to.to === 't' || t.to.from === 'e'),
      computeOutput: (t) => ({ from: { from: { from: 'e', to: 't' }, to: 't' }, to: { from: t.to.from, to: t.to.to } }),
      computeTerm: (t) => hasEventType(t.to.to)
        ? 'LH.LQ.Lx.Le.Q(Ly.H(y)(x)(e))'
        : 'LH.LQ.Lx.Q(Ly.H(y)(x))',
      term: 'LH.LQ.Lx.Q(Ly.H(y)(x))',
      desc: 'RaiseO ⟨e,⟨σ,t⟩⟩ → ⟨⟨⟨e,t⟩,t⟩,⟨σ,t⟩⟩: lifts the object position so a generalized quantifier can fill it, for any type σ (Hendriks 1993).' },
    { key: 'raiseS', name: 'RaiseS', group: 'Argument raising',
      matchFun: (t) => isFun(t) && isFun(t.to) && t.to.from === 'e' && t.to.to === 't',
      computeOutput: (t) => ({ from: t.from, to: { from: { from: { from: 'e', to: 't' }, to: 't' }, to: 't' } }),
      term: 'LH.Ly.LQ.Q(Lx.H(y)(x))',
      desc: 'RaiseS ⟨σ,⟨e,t⟩⟩ → ⟨σ,⟨⟨⟨e,t⟩,t⟩,t⟩⟩: lifts the subject position to a generalized quantifier, for any type σ (Hendriks 1993).' },
    { key: 'raiseTheta', name: 'RaiseO (θ-head)', group: 'Argument raising',
      // Raises the participant slot of a continuized θ-head ⟨e,B⟩ → ⟨⟨⟨e,t⟩,t⟩,B⟩,
      // where B = ⟨⟨⟨v,t⟩,t⟩,⟨⟨v,t⟩,t⟩⟩, so a quantificational DP can fill it in
      // situ — the event quantifier stays inside the verb, so no QR is needed (§11.4).
      matchFun: (t) => {
        const isCont = (x) => isFun(x) && isFun(x.from) && x.from.from === 'v' && x.from.to === 't' && x.to === 't';
        return isFun(t) && t.from === 'e' && isFun(t.to) && isCont(t.to.from) && isCont(t.to.to);
      },
      computeOutput: (t) => ({ from: { from: { from: 'e', to: 't' }, to: 't' }, to: t.to }),
      term: 'LH.LT.LQ.LV.T(Lx.H(x)(Q)(V))',
      desc: 'RaiseO on a continuized θ-head ⟨e,B⟩ → ⟨⟨⟨e,t⟩,t⟩,B⟩: lifts the participant slot so a quantificational DP combines in situ, with no quantifier raising (Hendriks 1993; Champollion 2014).' },
    // S155: the shifts of Coppock & Champollion's draft of September 2026 on a θ-head,
    // a function from events to their participant (§10.2.1, §10.3), and FREE-R, which
    // makes a sortal noun relational (chapter 6, appendix on possessives).
    { key: 'ind', name: 'IND', group: 'Thematic roles', input: '<v,e>', output: '<e,<v,t>>', term: 'LH.Lx.Le.(H(e)=x)',
      desc: 'IND ⟨v,e⟩ → ⟨e,⟨v,t⟩⟩: a θ-head, a function from events to their participant, takes an individual and gives the events whose participant that is, λxλe.θ(e) = x (Coppock & Champollion, §10.2.1).' },
    { key: 'indPlus', name: 'IND⁺', group: 'Thematic roles', input: '<v,e>', output: '<e,<<<v,t>,t>,<<v,t>,t>>>', term: 'LH.Lx.LQ.LV.Q(Le.[H(e)=x & V(e)])',
      desc: 'IND⁺ ⟨v,e⟩ → ⟨e,⟨⟨⟨v,t⟩,t⟩,⟨⟨v,t⟩,t⟩⟩⟩: IND where verbs are event quantifiers, λxλQλV.Q(λe.θ(e) = x ∧ V(e)) (Coppock & Champollion, §10.3).' },
    // S174: the same for a phrase of type ⟨e,t⟩, such as two hobbits (§10.2.1, §10.3)
    { key: 'pred', name: 'PRED', group: 'Thematic roles', input: '<v,e>', output: '<<e,t>,<v,t>>', term: 'LH.LP.Le.P(H(e))',
      desc: 'PRED ⟨v,e⟩ → ⟨⟨e,t⟩,⟨v,t⟩⟩: a θ-head takes a predicate and gives the events whose participant satisfies it, λPλe.P(θ(e)) (Coppock & Champollion, §10.2.1).' },
    { key: 'predPlus', name: 'PRED⁺', group: 'Thematic roles', input: '<v,e>', output: '<<e,t>,<<<v,t>,t>,<<v,t>,t>>>', term: 'LH.LP.LQ.LV.Q(Le.[P(H(e)) & V(e)])',
      desc: 'PRED⁺ ⟨v,e⟩ → ⟨⟨e,t⟩,⟨⟨⟨v,t⟩,t⟩,⟨⟨v,t⟩,t⟩⟩⟩: PRED where verbs are event quantifiers, λPλQλV.Q(λe.P(θ(e)) ∧ V(e)) (Coppock & Champollion, §10.3).' },
    { key: 'freeR', name: 'FREE-R', group: 'Possession', input: '<e,t>', output: '<e,<e,t>>', term: 'LP.Ly.Lx.[P(x) & R(y)(x)]',
      desc: 'FREE-R ⟨e,t⟩ → ⟨e,⟨e,t⟩⟩: a sortal noun becomes relational, with a free variable R whose value, such as ownership, the context gives (Coppock & Champollion, chapter 6, appendix on possessives).' },
    { key: 'rel', name: 'REL', group: 'Possession', input: '<<e,t>,<e,t>>', output: '<<e,<e,t>>,<e,<e,t>>>', term: 'LM.LH.Ly.M(H(y))',
      desc: 'REL ⟨⟨e,t⟩,⟨e,t⟩⟩ → ⟨⟨e,⟨e,t⟩⟩,⟨e,⟨e,t⟩⟩⟩: a modifier of sortal nouns, such as former, becomes a modifier of relational nouns, λfλRλy.f(R(y)) (Coppock & Champollion, chapter 6, appendix on possessives).' },
  ];
  // the type a function has once every argument is in
  const endsIn = (t) => (isFun(t) ? endsIn(t.to) : t);
  // EC accepts any predicate of an atomic argument: ⟨e,t⟩, ⟨v,t⟩, ⟨s,t⟩, …
  function isAtomicPredicate(t) {
    return t && typeof t === 'object' && t.from !== undefined
      && typeof t.from === 'string' && (t.to === 't' || (t.to && t.to.var));
  }
  function typeMatches(nodeType, op) {
    if (nodeType == null) return false;
    if (op.matchFun) return op.matchFun(nodeType);
    if (op.matchPred) return isAtomicPredicate(nodeType);
    const want = E.parseType(op.input);
    return E.typeEqual(stripVars(nodeType), want, {}) && E.typeEqual(want, stripVars(nodeType), {});
  }
  function stripVars(t) { // display-var → keep structure but compare leniently
    if (typeof t === 'string') return t;
    if (t.var) return t;            // a polymorphic slot; equality handles it
    if (t.prod) return { prod: [stripVars(t.prod[0]), stripVars(t.prod[1])] };
    if (t.from) return { from: stripVars(t.from), to: stripVars(t.to) };
    return t;
  }
  function applicableShifts(nodeType) {
    return SHIFTERS.filter((s) => typeMatches(nodeType, s));
  }
  function applyShift(op, nodeTerm, nodeType, typeEnv) {
    const termStr = (op.computeTerm && nodeType) ? op.computeTerm(nodeType) : op.term;
    const opTerm = E.parseCore(E.asciiToUnicode(termStr));   // shifter terms are written in the core language, whatever is on screen
    const term = norm(E.App(opTerm, nodeTerm));
    let type;
    if (op.computeOutput && nodeType) type = cleanType(op.computeOutput(nodeType));
    else if (op.matchPred) type = 't';
    else type = E.parseType(op.output);
    return { term, type, op: op.key, opName: op.name };
  }

  /* ---- candidate rules: ALL structural rules + ok/reason ---------------- */
  // For the rule chooser: returns FA, PM, NN (in that order), each annotated
  // with whether it applies and, if not, a human-readable reason. PA nodes are
  // handled separately by the view.
  // Interactive UI: all four rules with ok/reason. Uses the shared try* helpers;
  // IFA is reported independently of FA (the panel lists every rule).
  function candidateRules(children) {
    const FA = ruleHead('fa'), PM = ruleHead('pm'), NN = ruleHead('nn'), IFA = ruleHead('ifa');
    const n = children.length;
    const tyStr = (c) => (c && c.type != null) ? E.typeToStr(c.type) : '?';
    const twoTyped = n === 2 && children[0] && children[1] && children[0].type != null && children[1].type != null;
    const out = [];

    // Function Application + Predicate Modification
    if (twoTyped) {
      const [l, r] = children;
      const fa = tryFA(l, r);
      if (fa) out.push(Object.assign({}, FA, { ok: true, result: { term: fa.term, type: fa.type, raw: fa.raw }, raw: fa.raw }));
      else out.push(Object.assign({}, FA, { ok: false, reason: 'Neither sister is a function that takes the other as its argument. The sisters are type ' + tyStr(l) + ' and ' + tyStr(r) + '.' }));
      const pm = tryPM(l, r);
      if (pm) out.push(Object.assign({}, PM, { ok: true, result: { term: pm.term, type: pm.type, raw: pm.raw }, raw: pm.raw }));
      else out.push(Object.assign({}, PM, { ok: false, reason: 'Both sisters must be predicates ⟨A,t⟩ of the same type A. The sisters are ' + tyStr(l) + ' and ' + tyStr(r) + '.' }));
    } else {
      out.push(Object.assign({}, FA, { ok: false, reason: 'Function Application combines exactly two sisters; this node has ' + n + '.' }));
      out.push(Object.assign({}, PM, { ok: false, reason: 'Predicate Modification combines exactly two sisters; this node has ' + n + '.' }));
    }

    // Non-branching Node
    if (n === 1 && children[0] && children[0].type != null) {
      out.push(Object.assign({}, NN, { ok: true, result: { term: children[0].term, type: children[0].type } }));
    } else {
      out.push(Object.assign({}, NN, { ok: false, reason: 'Non-branching Node applies only to a node with exactly one child; this node has ' + n + '.' }));
    }

    // Intensional Function Application (independent of FA — the panel lists every rule)
    if (twoTyped) {
      const [l2, r2] = children;
      const ifa = tryIFA(l2, r2);
      if (ifa) out.push(Object.assign({}, IFA, { ok: true, result: { term: ifa.term, type: ifa.type, raw: ifa.raw }, raw: ifa.raw }));
      else out.push(Object.assign({}, IFA, { ok: false, reason: 'IFA requires one sister of type ⟨⟨s,σ⟩,τ⟩ and the other of type σ. Sisters here are type ' + tyStr(l2) + ' and ' + tyStr(r2) + '.' }));
    } else {
      out.push(Object.assign({}, IFA, { ok: false, reason: 'IFA combines exactly two sisters; this node has ' + n + '.' }));
    }

    return out;
  }

  /* ---- tree parsing (labeled brackets) ---------------------------------- */
  // Node ids are LOCAL to each parse (k0, k1, … in traversal order), so the
  // same tree always yields the same ids. The old module-global counter made
  // ids depend on session parse ORDER — which silently orphaned persisted
  // partial-derivation work across reloads (W14, review 1.5).
  function parseTree(src) {
    let _nid = 0;
    let i = 0;
    const ws = () => { while (i < src.length && /\s/.test(src[i])) i++; };
    function node() {
      ws();
      if (src[i] === '[') {
        i++; ws();
        let label = null;
        if (src[i] === '.') { i++; let j = i; while (j < src.length && !/\s/.test(src[j]) && src[j] !== ']' && src[j] !== '[') j++; label = src.slice(i, j); i = j; }
        const children = [];
        ws();
        while (i < src.length && src[i] !== ']') { children.push(node()); ws(); }
        if (src[i] === ']') i++;
        return { id: 'k' + (_nid++), label, children };
      }
      let j = i;
      while (j < src.length && !/\s/.test(src[j]) && src[j] !== ']' && src[j] !== '[' && src[j] !== '=') j++;
      const word = src.slice(i, j); i = j;
      // S91: an entry given in the tree, word=entry; (Lambda Calculator files)
      if (src[i] === '=') {
        const end = src.indexOf(';', i);
        const entry = src.slice(i + 1, end < 0 ? src.length : end).trim();
        i = end < 0 ? src.length : end + 1;
        return { id: 'k' + (_nid++), word, entry, children: [] };
      }
      return { id: 'k' + (_nid++), word, children: [] };
    }
    return node();
  }

  /* ---- tree conventions (S91) ------------------------------------------- */
  // A COMPOSE tree writes a trace t1 or t_1 (the variable x1, of type e; S147:
  // of another type where one is written, t_1<s>) and a bare index 1
  // (Predicate Abstraction over the variable of that index). A tree read from a Lambda
  // Calculator file (set.syntax 'lc') follows that program's conventions
  // (wiki, "Exercise File Format", Tree Exercises): a trace or an indexed
  // pronoun (t_1, he_1, him_2, …) denotes the variable of its index, of type e
  // unless it carries a type (t_1<et>, t<n>_1); a relative pronoun with an
  // index (who_1, which_1, that_1, what_1, such_1; typed, which<e>_3) and a
  // bare index (1; typed, 1<n>) bind that index by Predicate Abstraction, over
  // the index's type; a word in round brackets, (is), is vacuous and takes no
  // part in the composition.
  const LC_PRONOUN = /^(t|he|she|it|him|her|himself|herself|itself|his|hers|its|theirs)(<.+>)?(_?)(\d+)(<.+>)?$/i;
  const LC_INDEX = /^(?:(?:that|what|which|who|such)(<.+>)?_)?(\d+)(<.+>)?$/i;
  const isLC = (set) => !!(set && set.syntax === 'lc');
  const isLeaf = (n) => !!n && !!n.word && !(n.children && n.children.length);
  const lcTypeOf = (str) => { if (!str) return null; try { return E.lcCurry(E.parseType(str)); } catch (e) { return null; } };
  // S147: a COMPOSE tree gives a trace another type by writing the type after it,
  // t_1<s> or t_2<s,t>; its index takes that type everywhere in the tree. A
  // world pronoun is w_1<s>, the variable of index 1 where no phrase has moved.
  const TYPED_LEAF = /^(t|w)_?(\d+)<(.*)>$/i;
  // S148: an index may carry the type itself, 2<s>, where nothing it binds does
  const TYPED_INDEX = /^(\d+)<(.*)>$/;
  // the type written on a leaf, or null where it is no whole type
  function writtenType(src) {
    let depth = 0;
    for (const c of src) { if (c === '<') depth++; if (c === '>' && --depth < 0) return null; }
    if (depth || !/^[A-Za-z<>,\s]+$/.test(src)) return null;
    const whole = (t) => (typeof t === 'string' ? /^[a-z]$/i.test(t) : isFun(t) && whole(t.from) && whole(t.to));
    const t = lcTypeOf(src.length === 1 ? src : '<' + src + '>');
    return t && whole(t) ? t : null;
  }
  // a trace or indexed pronoun: { idx, type|null }, or null
  function traceOf(set, word) {
    if (!word) return null;
    if (!isLC(set)) {
      const m = word.match(/^t_?(\d+)$/i);
      if (m) return { idx: m[1], type: null };
      const w = word.match(TYPED_LEAF), ty = w && !(set && set.idiom) ? writtenType(w[3]) : null;
      return ty && (w[1].toLowerCase() === 't' || ty === 's') ? { idx: w[2], type: ty } : null;
    }
    const m = word.match(LC_PRONOUN);
    if (!m || (m[1].toLowerCase() !== 't' && m[3] !== '_')) return null;
    return { idx: m[4], type: lcTypeOf(m[2] || m[5]) };
  }
  // the index a leaf binds by Predicate Abstraction, or null
  function indexOf(set, node) {
    if (!isLeaf(node)) return null;
    if (!isLC(set)) {
      if (/^\d+$/.test(node.word)) return node.word;
      const w = node.word.match(TYPED_INDEX);
      return w && !(set && set.idiom) && writtenType(w[2]) ? w[1] : null;
    }
    const m = node.word.match(LC_INDEX); return m ? m[2] : null;
  }
  // The variable of an index, which its traces mean and Predicate Abstraction
  // binds: x₁, and in a COMPOSE tree w₁ for a world and p₁ for a proposition.
  // Index 0 keeps x, since w0 is the world of evaluation; so does an index whose
  // variable the worksheet has declared as a constant.
  function indexVar(set, idx, type) {
    const l = isLC(set) || type == null ? 'x' : type === 's' ? 'w' : isFun(type) && type.from === 's' && type.to === 't' ? 'p' : 'x';
    return (l === 'x' || /^0+$/.test(idx) || (set && set.constEnv && set.constEnv[l + idx] !== undefined) ? 'x' : l) + idx;
  }
  // a leaf as it is shown: without the type written on it
  function plainLeaf(word) {
    const ix = String(word || '').match(TYPED_INDEX);
    if (ix) return ix[1];
    const m = String(word || '').match(TYPED_LEAF);
    return !m ? String(word || '') : m[1].toLowerCase() === 't' ? 't_' + m[2] : m[1] + m[2].replace(/\d/g, (d) => '₀₁₂₃₄₅₆₇₈₉'[d]);
  }
  // What is wrong with the types written in a tree, in words: a type that cannot
  // be read, and an index given two types.
  function typedLeafIssues(set, root) {
    const out = [], seen = {};
    if (isLC(set) || (set && set.idiom)) return out;
    (function scan(n) {
      if (isLeaf(n)) {
        const w = n.word.match(TYPED_INDEX), wt = w && writtenType(w[2]);
        const m = n.word.match(TYPED_LEAF), tr = w ? wt && { idx: w[1], type: wt } : m && traceOf(set, n.word);
        if (w && !wt) out.push({ word: n.word, msg: 'The type on the index `' + n.word + '` cannot be read. An index over worlds is `1<s>`.' });
        if (m && !tr) out.push({ word: n.word, msg: m[1].toLowerCase() === 'w' && writtenType(m[3]) ? '`' + n.word + '` is a world pronoun, so its type is `<s>`.' : 'The type on `' + n.word + '` cannot be read. A trace of a world is `t_1<s>`, and of a proposition `t_1<s,t>`.' });
        if (tr) {
          const ty = E.typeToStr(tr.type);
          if (seen[tr.idx] === undefined) seen[tr.idx] = ty;
          else if (seen[tr.idx] !== ty) out.push({ word: n.word, msg: 'The index ' + tr.idx + ' has two types in this tree, ' + seen[tr.idx] + ' and ' + ty + '.' });
        }
      }
      (n.children || []).forEach(scan);
    })(root);
    return out;
  }
  function isVacuous(set, node) { return isLC(set) && isLeaf(node) && /^\(.+\)$/.test(node.word); }
  // index → the type written on any trace, pronoun or index of that index in the tree
  function indexTypes(set, root) {
    const out = {};
    if (set && set.idiom) return out;
    (function scan(n) {
      if (!n) return;
      if (isLeaf(n)) {
        const tr = traceOf(set, n.word); if (tr && tr.type && !out[tr.idx]) out[tr.idx] = tr.type;
        const w = !isLC(set) && n.word.match(TYPED_INDEX), wt = w && writtenType(w[2]); if (wt && !out[w[1]]) out[w[1]] = wt;
        const m = isLC(set) && indexOf(set, n) !== null ? n.word.match(LC_INDEX) : null;
        const it = m ? lcTypeOf(m[1] || m[3]) : null; if (it && !out[m[2]]) out[m[2]] = it;
      }
      (n.children || []).forEach(scan);
    })(root);
    return out;
  }
  // an entry written in the tree (word=entry;), read once per worksheet
  const _inline = new WeakMap();
  function inlineEntry(set, src) {
    let c = _inline.get(set); if (!c) { c = {}; _inline.set(set, c); }
    if (c[src]) return c[src];
    let term = null, type = null, err = null;
    const pr = parseIn(set, src);
    if (pr.ok) { term = pr.ast; try { type = inferType(term, set.typeEnv || {}, { lc: isLC(set) }); } catch (e) { err = e.message; } }
    else err = pr.error;
    return (c[src] = { words: [], src, term, type, err });
  }
  // The meaning of a leaf, {term, type, rule}, or null. A word defined more
  // than once (Lambda Calculator files) also gets `alts`, its readable entries,
  // and `alt`, the one `choice` picks (default the first); the student chooses.
  function leafMeaning(set, node, idxTypes, choice) {
    const w = node.word;
    const tr = traceOf(set, w);
    if (tr) { const type = tr.type || (idxTypes && idxTypes[tr.idx]) || 'e'; return { term: E.Sym(indexVar(set, tr.idx, type)), type, rule: 'trace' }; }
    if (indexOf(set, node) !== null || isVacuous(set, node)) return null;   // binder index or vacuous word — not a meaning
    if (node.entry != null) { const lx = inlineEntry(set, node.entry); return lx.term && lx.type ? { term: lx.term, type: lx.type, rule: 'lex' } : null; }
    const alts = set.lexAlts && set.lexAlts[w] ? set.lexAlts[w].filter((a) => a.term && a.type) : null;
    if (alts && alts.length > 1) {
      const alt = Math.max(0, Math.min(choice || 0, alts.length - 1));
      return { term: alts[alt].term, type: alts[alt].type, rule: 'lex', alts, alt };
    }
    const lx = set.lex[w];
    if (lx && lx.term) return { term: lx.term, type: lx.type, rule: 'lex' };
    return null;
  }

  /* ---- entries the student writes (S109) -------------------------------- */
  // A lexicon entry marked "studentWrites" is left for the student: its words
  // have no meaning in the tree until an entry is accepted, and the worksheet's
  // denotation is the key it is checked against. The solver still reads the key.
  // The name an accepted entry is saved under: the entry's first word, so that
  // a synonym added later does not lose it.
  const entryKey = (entry) => String((entry && entry.words && entry.words[0]) || '');
  // The entry a leaf waits for, or null: not a trace, an index or a vacuous
  // word, nor a leaf with an entry of its own in the tree.
  function studentEntryOf(set, node) {
    if (!set || !node || !node.word || (node.children && node.children.length)) return null;
    if (node.entry != null || traceOf(set, node.word) || indexOf(set, node) !== null || isVacuous(set, node)) return null;
    const lx = set.lex && Object.prototype.hasOwnProperty.call(set.lex, node.word) ? set.lex[node.word] : null;
    return lx && lx.studentWrites && lx.term && lx.type ? lx : null;
  }
  // Read an entry as it is typed: { ok, term, type }, or { ok: false, stage }
  // with stage 'empty', 'read' (not a term) or 'type' (its types clash, with
  // `error`). `bare` names a lone undeclared symbol, whose type is unknown.
  function readEntry(set, src) {
    if (!String(src || '').trim()) return { ok: false, stage: 'empty' };
    const pr = parseIn(set, src);
    if (!pr.ok) return { ok: false, stage: 'read', error: pr.error };
    let type;
    try { type = inferType(pr.ast, set.typeEnv, isLC(set) ? { lc: true } : undefined); }
    catch (ex) { return { ok: false, stage: 'type', term: pr.ast, error: ex.message }; }
    const bare = pr.ast.t === 'sym' && set.typeEnv[pr.ast.name] === undefined && !/^\d+$/.test(pr.ast.name) ? pr.ast.name : null;
    return { ok: true, term: pr.ast, type, bare };
  }
  const permutations = (xs) => (xs.length < 2 ? [xs] : xs.reduce((out, x, i) =>
    out.concat(permutations(xs.slice(0, i).concat(xs.slice(i + 1))).map((r) => [x].concat(r))), []));
  // Check an entry against its key. { ok: true, term, type } when it is
  // equivalent (α, β, η, and the order of conjuncts and disjuncts) and of the
  // same type; else { ok: false, why } with why one of
  //   'empty' | 'read' | 'type' (types clash inside it, `error`)
  //   'constants'  right but for the names of its constants (`names`, the key's)
  //   'unbound'    a variable no λ or quantifier binds (`names`)
  //   'letters'    equivalent, but its variables give it another type (`type`)
  //   'othertype'  of another type than the key (`type`)
  //   'meaning'    of the right type, with another meaning
  function checkEntry(set, entry, src) {
    const rd = readEntry(set, src);
    if (!rd.ok) return { ok: false, why: rd.stage, error: rd.error };
    const same = (t) => { try { return E.equivACη(E.normalize(t), E.normalize(entry.term)); } catch (ex) { return false; } };
    const mine = E.freeVars(rd.term), keys = E.freeVars(entry.term);
    // An undeclared constant takes its type from its use. An η-reduced entry
    // (hobbit for λx.hobbit(x)) does not use it, so the key's use of it counts.
    const env = Object.assign({}, set.typeEnv);
    let type = rd.type;
    try {
      const opts = isLC(set) ? { lc: true } : undefined;
      for (const c of keys) if (env[c] === undefined) env[c] = inferType(E.Lam(c, entry.term), set.typeEnv, opts).from;
      type = inferType(rd.term, env, opts);
    } catch (ex) { type = rd.type; }
    const typed = E.typeEqual(type, entry.type);
    if (same(rd.term)) {
      if (!typed) return { ok: false, why: 'letters', type };
      return { ok: true, term: E.isNormal(rd.term) ? rd.term : E.normalize(rd.term), type };
    }
    const extra = [...mine].filter((n) => !keys.has(n)), missing = [...keys].filter((n) => !mine.has(n));
    if (extra.length && extra.length === missing.length && extra.length <= 3) {
      for (const perm of permutations(missing)) {
        let t = rd.term;
        extra.forEach((n, i) => { t = E.subst(t, n, E.Sym('\u0001' + i)); });
        perm.forEach((n, i) => { t = E.subst(t, '\u0001' + i, E.Sym(n)); });
        if (same(t)) return { ok: false, why: 'constants', names: perm, wrote: extra };
      }
    }
    const loose = extra.filter((n) => set.typeEnv[n] !== undefined && !(set.constEnv && set.constEnv[n] !== undefined));
    if (loose.length) return { ok: false, why: 'unbound', names: loose };
    return typed ? { ok: false, why: 'meaning', type } : { ok: false, why: 'othertype', type };
  }
  // The outline of an entry for a hint: its λs in order, or null without any.
  function entryOutline(entry) {
    const vs = [];
    let t = entry && entry.term;
    while (t && t.t === 'lam') { vs.push('λ' + t.v + '.'); t = t.body; }
    return vs.length ? vs.join('') + ' …' : null;
  }
  // The variables the worksheet declares, by type: [{ type, names }]. A bound
  // letter takes its type from here, so the student reads them as they write.
  function declaredVariables(set) {
    const by = new Map();
    for (const n of Object.keys((set && set.typeEnv) || {})) {
      if (set.constEnv && set.constEnv[n] !== undefined) continue;
      const k = E.typeToStr(set.typeEnv[n]);
      if (!by.has(k)) by.set(k, { type: set.typeEnv[n], names: [] });
      by.get(k).names.push(n);
    }
    return [...by.values()];
  }

  /* ---- solver: compute meaning of a whole tree -------------------------- */
  // Returns map nodeId → {term, type, rule} for every computable node
  // (leaves included, so the UI can read any node's target meaning). Where a
  // word has several entries, the first choice of entries that composes the
  // root is the one returned.
  function solveTree(root, set) {
    if (set && set.idiom === 'aps') return solveTreeSL(root, set);
    const idxTypes = indexTypes(set, root);
    const altLeaves = [];
    (function scan(n) {
      if (!n.children || !n.children.length) { const m = n.word ? leafMeaning(set, n, idxTypes) : null; if (m && m.alts) altLeaves.push({ id: n.id, n: m.alts.length }); }
      else n.children.forEach(scan);
    })(root);
    if (!altLeaves.length) return solveOnce(root, set, idxTypes, {});
    const choice = {};
    let first = null, tries = 0;
    function search(k) {
      if (tries > 512) return null;
      if (k === altLeaves.length) { tries++; const r = solveOnce(root, set, idxTypes, choice); if (!first) first = r; return r[root.id] ? r : null; }
      for (let i = 0; i < altLeaves[k].n; i++) { choice[altLeaves[k].id] = i; const r = search(k + 1); if (r) return r; }
      return null;
    }
    return search(0) || first;
  }
  function solveOnce(root, set, idxTypes, choice) {
    const result = {};
    const fc = !!(set && set.config && set.config.fc);
    function solve(node) {
      if (!node.children || node.children.length === 0) {
        const m = node.word ? leafMeaning(set, node, idxTypes, choice[node.id]) : null;
        return m ? (result[node.id] = m) : null;
      }
      // Predicate Abstraction node:  [.LP i  S ]  (or any label with a numeric first child)
      const idxChild = node.children.find((c) => indexOf(set, c) !== null);
      const realKids = node.children.filter((c) => indexOf(set, c) === null && !isVacuous(set, c));
      const lambdaLabel = (node.label || '').match(/^\u03bb(\d+)$/);
      const paIdx = (idxChild && realKids.length === 1) ? indexOf(set, idxChild)
                  : (lambdaLabel && node.children.length === 1) ? lambdaLabel[1] : null;
      const paChild = paIdx ? (idxChild ? realKids[0] : node.children[0]) : null;
      if (paIdx && paChild) {
        const inner = solve(paChild);
        if (!inner || inner.type == null) return null;
        const vname = indexVar(set, paIdx, idxTypes[paIdx]);
        const rawTerm = E.Lam(vname, inner.term);
        const ni = normInfo(rawTerm);
        const paRes = { term: ni.term, raw: rawTerm, idx: paIdx,
          type: cleanType({ from: refreshVars(idxTypes[paIdx] || 'e', {}), to: refreshVars(inner.type, {}) }), rule: 'PA' };
        if (!ni.complete) paRes.incomplete = true;
        return (result[node.id] = paRes);
      }
      const kids = realKids.map(solve);
      if (kids.some((k) => !k || k.type == null)) return null;
      const rules = applicable(kids, { fc, efa: !!(set && set.config && set.config.efa) });
      if (rules.length === 0) return null;
      const chosen = rules[0];
      const solved = { term: chosen.result.term, type: chosen.result.type, raw: chosen.raw, rule: chosen.abbr || chosen.key };
      if (chosen.incomplete || (chosen.result && chosen.result.incomplete)) solved.incomplete = true;
      return (result[node.id] = solved);
    }
    solve(root);
    // S91: on a Lambda Calculator worksheet a polymorphic node may satisfy
    // several rules (two sisters of type ⟨'a,t⟩: FA either way, and PM; the
    // program asks which). When the first choice everywhere leaves the root
    // without a meaning, search the other choices for one that composes it.
    if (!result[root.id] && isLC(set)) { const found = searchRules(root, set, idxTypes, choice, fc); if (found) return found; }
    return result;
  }
  function searchRules(root, set, idxTypes, choice, fc) {
    const CAP = 24;
    function alts(node) {
      if (!node.children || node.children.length === 0) {
        const m = node.word ? leafMeaning(set, node, idxTypes, choice[node.id]) : null;
        return m ? [{ m, map: { [node.id]: m } }] : [];
      }
      const idxChild = node.children.find((c) => indexOf(set, c) !== null);
      const realKids = node.children.filter((c) => indexOf(set, c) === null && !isVacuous(set, c));
      const lambdaLabel = (node.label || '').match(/^\u03bb(\d+)$/);
      const paIdx = (idxChild && realKids.length === 1) ? indexOf(set, idxChild) : (lambdaLabel && node.children.length === 1) ? lambdaLabel[1] : null;
      const out = [];
      if (paIdx) {
        for (const inner of alts(idxChild ? realKids[0] : node.children[0])) {
          if (inner.m.type == null) continue;
          const rawTerm = E.Lam(indexVar(set, paIdx, idxTypes[paIdx]), inner.m.term), ni = normInfo(rawTerm);
          const m = { term: ni.term, raw: rawTerm, idx: paIdx, type: cleanType({ from: refreshVars(idxTypes[paIdx] || 'e', {}), to: refreshVars(inner.m.type, {}) }), rule: 'PA' };
          out.push({ m, map: Object.assign({}, inner.map, { [node.id]: m }) });
        }
        return out;
      }
      let combos = [{ ms: [], map: {} }];
      for (const k of realKids) {
        const ka = alts(k); if (!ka.length) return [];
        const next = [];
        for (const c of combos) for (const a of ka) { if (next.length < CAP) next.push({ ms: c.ms.concat(a.m), map: Object.assign({}, c.map, a.map) }); }
        combos = next;
      }
      for (const c of combos) {
        if (c.ms.some((m) => m.type == null)) continue;
        const rules = applicable(c.ms, { fc });
        // Function Application the other way round, which applicable() leaves out
        if (c.ms.length === 2) {
          const fa = rules.find((r) => r.key === 'fa');
          const rev = fa ? (fa.order === 'lr' ? tryFA(c.ms[1], c.ms[0]) : null) : null;
          if (rev) rules.push({ key: 'fa', abbr: 'FA', raw: rev.raw, result: { term: rev.term, type: rev.type } });
        }
        for (const r of rules) {
          if (out.length >= CAP) break;
          const m = { term: r.result.term, type: r.result.type, raw: r.raw, rule: r.abbr || r.key };
          out.push({ m, map: Object.assign({}, c.map, { [node.id]: m }) });
        }
      }
      return out;
    }
    const top = alts(root);
    return top.length ? top[0].map : null;
  }

  // the type a shift gives a node of type t
  const shiftOutput = (op, t) => (op.computeOutput ? cleanType(op.computeOutput(t)) : op.matchPred ? 't' : E.parseType(op.output));

  /* ---- structures that do not compose (S91) ----------------------------- */
  // Which nodes of a tree some derivation the worksheet allows can give a
  // meaning: every rule `allow` admits, as the views admit them (FA, PM, NN
  // and IFA unless switched off, Predicate Abstraction unless switched off,
  // Function Composition when on); any chain of up to two allowed type shifts
  // at any node; Quantifier Raising where allowed, read at the level of types
  // (a node of type ⟨⟨σ,t⟩,t⟩ may leave its trace, of type σ); and every entry
  // of a word. The search asks only whether a composition exists, so it runs
  // the rules on placeholder terms and keeps types. It errs towards finding
  // one: raising is credited without a landing site.
  // A failure point is a node that no such derivation composes although each
  // of its daughters can be composed: the structure itself fails there.
  // Returns { reach: nodeId → [type], failures: [nodeId] }.
  function compositionReach(root, set, allow) {
    const out = { reach: {}, failures: [] };
    if (!root || (set && set.idiom === 'aps')) return out;
    const a = allow || {};
    const ruleOn = (k) => a[k] !== false;
    const shifts = SHIFTERS.filter((op) => a.shift && a.shift[op.key]);
    const idxTypes = indexTypes(set, root);
    const CAP = 24;
    const add = (map, t) => { if (t == null) return; const k = E.typeToStr(t); if (!(k in map) && Object.keys(map).length < CAP) map[k] = t; };
    const close = (map) => {
      for (let depth = 0; depth < 2; depth++) for (const t of Object.values(map)) for (const op of shifts) if (typeMatches(t, op)) add(map, shiftOutput(op, t));
      if (a.qr) for (const t of Object.values(map)) if (isFun(t) && isFun(t.from) && t.to === 't' && t.from.to === 't') add(map, t.from.from);
      return map;
    };
    const ph = (t) => ({ term: E.Sym('φ'), type: t });
    const some = (map) => Object.keys(map).length > 0;
    function visit(node) {
      const got = {};
      if (!node.children || !node.children.length) {
        const m = node.word ? leafMeaning(set, node, idxTypes) : null;
        if (m) (m.alts ? m.alts.map((x) => x.type) : [m.type]).forEach((t) => add(got, t));
        out.reach[node.id] = Object.values(close(got));
        return got;
      }
      const idxChild = node.children.find((c) => indexOf(set, c) !== null);
      const realKids = node.children.filter((c) => indexOf(set, c) === null && !isVacuous(set, c));
      const lambdaLabel = (node.label || '').match(/^\u03bb(\d+)$/);
      const paIdx = (idxChild && realKids.length === 1) ? indexOf(set, idxChild) : (lambdaLabel && node.children.length === 1) ? lambdaLabel[1] : null;
      let kids;
      if (paIdx) {
        const inner = visit(idxChild ? realKids[0] : node.children[0]);
        kids = [inner];
        if (a.pa !== false) for (const t of Object.values(inner)) add(got, cleanType({ from: refreshVars(idxTypes[paIdx] || 'e', {}), to: refreshVars(t, {}) }));
      } else {
        kids = realKids.map(visit);
        if (kids.length === 1 && ruleOn('nn')) Object.values(kids[0]).forEach((t) => add(got, t));
        if (kids.length === 2) {
          for (const l of Object.values(kids[0])) for (const r of Object.values(kids[1])) {
            const L = ph(l), R = ph(r);
            if (ruleOn('fa')) { const x = tryFA(L, R); if (x) add(got, x.type); const y = tryFA(R, L); if (y) add(got, y.type); }
            if (ruleOn('pm')) { const x = tryPM(L, R); if (x) add(got, x.type); }
            if (ruleOn('ifa')) { const x = tryIFA(L, R); if (x) add(got, x.type); }
            if (a.fc) { const x = tryFC(L, R); if (x) add(got, x.type); }
            if (a.efa) { const x = tryEFA(L, R); if (x) add(got, x.type); }
          }
        }
      }
      if (!some(got) && kids.length && kids.every(some)) out.failures.push(node.id);
      out.reach[node.id] = Object.values(close(got));
      return got;
    }
    visit(root);
    return out;
  }

  // S117: where every rule is refused at a node whose daughters have meanings,
  // what the worksheet allows that lets the node compose after all: the ids of
  // the nodes under it that a type shift helps, and of the phrases that help
  // when raised (one of type ⟨⟨σ,t⟩,t⟩ leaves a trace of type σ). `undo` has the
  // nodes whose own type shift is in the way, where nothing else helps. All are
  // empty where the worksheet allows neither. `at` reads the student's
  // derivation: `typeOf(node)` is the type a node has, `raises(node)` says
  // whether a phrase can raise, and `before(node)` is the type a shifted node
  // had before its shifts. The daughters are tried first and the nodes under them only if
  // no daughter helps; everything beside the way up stays as it is. Types only,
  // as in compositionReach.
  function waysOn(set, root, node, at, allow) {
    const a = allow || {}, none = { shift: [], raise: [], undo: [] }, typeOf = at.typeOf;
    const ops = SHIFTERS.filter((op) => a.shift && a.shift[op.key]);
    if (!node || (set && set.idiom === 'aps') || (!ops.length && !a.qr)) return none;
    const on = (k) => a[k] !== false, ph = (t) => ({ term: E.Sym('φ'), type: t });
    const idxTypes = indexTypes(set, root);
    const real = (n) => (n.children || []).filter((c) => indexOf(set, c) === null && !isVacuous(set, c));
    const binder = (n) => {                     // the index a Predicate Abstraction node binds
      const kids = n.children || [], idx = kids.find((c) => indexOf(set, c) !== null), lam = (n.label || '').match(/^\u03bb(\d+)$/);
      return idx && real(n).length === 1 ? indexOf(set, idx) : lam && kids.length === 1 ? lam[1] : null;
    };
    // the types n can take when its daughters have one of these types each
    const mother = (n, lists) => {
      const out = [], b = binder(n);
      if (b) return on('pa') ? lists[0].map((t) => cleanType({ from: refreshVars(idxTypes[b] || 'e', {}), to: refreshVars(t, {}) })) : [];
      if (lists.length === 1) return on('nn') ? lists[0] : [];
      if (lists.length !== 2) return [];
      for (const l of lists[0]) for (const r of lists[1]) {
        const L = ph(l), R = ph(r);
        const put = (x) => { if (x && !out.some((t) => E.typeToStr(t) === E.typeToStr(x.type))) out.push(x.type); };
        if (on('fa')) { put(tryFA(L, R)); put(tryFA(R, L)); }
        if (on('pm')) put(tryPM(L, R));
        if (on('ifa')) put(tryIFA(L, R));
        if (a.fc) put(tryFC(L, R));
        if (a.efa) put(tryEFA(L, R));
      }
      return out;
    };
    const step = (ts) => ts.flatMap((t) => ops.filter((op) => typeMatches(t, op)).map((op) => shiftOutput(op, t)));
    const shifted = (from, n) => { let ts = from, all = []; for (let k = 0; k < n; k++) { ts = step(ts); all = all.concat(ts); } return all; };
    const last = (p) => p[p.length - 1];
    // does the node compose when the last node of the path has one of `types`?
    // `also` lets one other daughter on the way take a shift as well
    const works = (path, types, also) => {
      let cur = types;
      for (let k = path.length - 1; k > 0 && cur.length; k--) {
        const up = path[k - 1];
        const lists = real(up).map((c) => { if (c === path[k]) return cur; const t = typeOf(c); return t == null ? [] : also ? [t].concat(step([t])) : [t]; });
        cur = lists.some((x) => !x.length) ? [] : mother(up, lists);
      }
      return cur.length > 0;
    };
    const levels = [];
    for (let level = [[node]]; level.length;) {
      level = level.flatMap((p) => real(p[p.length - 1]).map((c) => p.concat(c))).filter((p) => typeOf(last(p)) != null);
      levels.push(level);
    }
    for (const level of levels) {
      const out = { shift: [], raise: [], undo: [] };
      const trace = (p) => { const t = typeOf(last(p)); return a.qr && at.raises(last(p)) && isFun(t) && isFun(t.from) ? [t.from.from] : []; };
      const chain = (n) => (p) => shifted([typeOf(last(p))], n);
      const pick = (list, typesOf, also) => level.filter((p) => { const ts = typesOf(p); return ts.length && works(p, ts, also); }).forEach((p) => list.push(last(p).id));
      pick(out.shift, chain(1));
      pick(out.raise, trace);
      if (!out.shift.length) pick(out.shift, chain(2));
      if (!out.shift.length && !out.raise.length) { pick(out.shift, chain(1), true); pick(out.raise, trace, true); }
      if (out.shift.length || out.raise.length) return out;
    }
    for (const level of levels) {
      const undo = level.filter((p) => { const t = at.before && at.before(last(p)); return t != null && works(p, [t].concat(shifted([t], 2))); });
      if (undo.length) return { shift: [], raise: [], undo: undo.map((p) => last(p).id) };
    }
    return none;
  }

  /* ---- the aps idiom (S86) ---------------------------------------------- */
  // Altshuler, Parsons & Schwarzschild, A Course in Semantics (2019), §3.10,
  // §4.8 and §5.4. An LF tree is translated into SL (engine.js, "SL" section) by
  // the book's rules, and the Wellformedness Filter keeps the results that are
  // expressions of SL. The filter is a check over categories, and a category is
  // read off an engine type:
  //   individual constant or variable  σ          one-place predicate  ⟨σ,t⟩
  //   two-place predicate  ⟨σ,⟨σ′,t⟩⟩              formula              t
  //   quantifier awaiting its scope  ⟨⟨σ,t⟩,t⟩, with the shape [Q u: φ]
  // A quantifier is a category of its own here. The book's text gives [Q u: φ]
  // no category; exercise (3.9) and table 3.4 offer the revision that does, and
  // the filter needs it to judge a determiner phrase at its own node (S86, owner
  // decision).
  //
  // Tree conventions: `every_x` is a leaf indexed x; `x` alone is the copy of an
  // index that Quantifier Raising leaves behind; `she_x` is an indexed pronoun.
  // No node binds a variable: a raised quantifier binds its index when Merge
  // writes it in front of its scope.
  const SL_KINDS = ['pronoun', 'relative', 'conjunction'];
  const SL_CAT_NAME = { term: 'an individual constant or variable', pred1: 'a one-place predicate', pred2: 'a two-place predicate',
    formula: 'a formula', quantifier: 'a quantifier', det: 'a quantifier symbol', neg: 'the negation symbol' };
  const isSort = (t) => typeof t === 'string' && t !== 't';
  function slCategory(m) {
    if (!m || !m.term) return null;
    if (E.slIsQuantSym(m.term)) return 'det';
    if (E.slIsPrefix(m.term)) return 'quantifier';
    if (E.slIsNeg(m.term)) return 'neg';
    const t = m.type;
    if (t === 't') return 'formula';
    if (isSort(t)) return 'term';
    if (isFun(t) && isSort(t.from)) {
      if (t.to === 't') return 'pred1';
      if (isFun(t.to) && isSort(t.to.from) && t.to.to === 't') return 'pred2';
    }
    return null;
  }
  // S159: the category as the badges name it, in place of a type: the book states
  // none. A constant is told from a variable by its letter, as SL writes the two.
  const SL_CAT_SHORT = { const: 'individual constant', var: 'variable', pred1: 'one-place predicate', pred2: 'two-place predicate',
    formula: 'formula', quantifier: 'quantifier', det: 'quantifier symbol', neg: 'negation' };
  function slKind(m) {
    const c = slCategory(m);
    if (c !== 'term') return c;
    return m.term.t === 'sym' && /^[a-z]['’\d]*$/.test(m.term.name) ? 'var' : 'const';
  }
  // A leaf that carries an index, every_x: its word and the index, or null.
  function slIndexed(set, word) {
    const m = set && set.idiom ? String(word || '').match(/^(.+)_([A-Za-z][A-Za-z0-9'’]*)$/) : null;
    return m && set.lex[m[1]] && set.typeEnv[m[2]] !== undefined ? { word: m[1], index: m[2] } : null;
  }
  const slShow = (m) => E.slToStr(m.term);
  const slIsA = (m) => SL_CAT_NAME[slCategory(m)] || 'not an expression of SL';

  // `typed` marks the steps a student writes out (S86, owner decision: the
  // non-trivial steps only, read off the book's rule table, §3.10 and table 4.1).
  // Merge, PredCon and Conjunction write the translations of the daughters side
  // by side, so they resolve on choosing the rule. IndexedDaughter, RelPro (59)
  // and EvExist (24) each put the index of a daughter into the translation, so
  // they are written out. So is the Merge that writes a quantifier in front of
  // its scope: the step that fixes the scope.
  const SL_RULES = {
    merge:   { key: 'merge',   name: 'Merge',           abbr: 'Merge',           desc: 'Write the translation of one daughter in front of the other’s, in parentheses: α′(β′). The Wellformedness Filter keeps the order that is an expression of SL.' },
    predcon: { key: 'predcon', name: 'PredCon',         abbr: 'PredCon',         desc: 'Conjoin the translations of two one-place predicates: (α′ ⊓ β′).' },
    idx:     { key: 'idx',     name: 'IndexedDaughter', abbr: 'IndexedDaughter', desc: 'A daughter indexed u and its sister, a one-place predicate, form a quantifier: [α′u: β′(u)].' },
    conj:    { key: 'conj',    name: 'Conjunction',     abbr: 'Conjunction',     desc: 'A node with the daughters and, α, β translates as (α′ & β′).' },
    relpro:  { key: 'relpro',  name: 'RelPro',          abbr: 'RelPro',          desc: 'A relative pronoun indexed u and its sister, a formula, form a one-place predicate: λu.α′.' },
    evex:    { key: 'evex',    name: 'EvExist',         abbr: 'EvExist',         desc: 'An ∃ indexed u and its sister, a one-place predicate of events, form a formula: [∃u: Event(u)](α′(u)). A temporary rule of chapter 4, eliminated in chapter 5.' },
  };
  const SL_RULE_ORDER = ['merge', 'predcon', 'idx', 'conj', 'relpro', 'evex'];

  // S165: the two potential translations of Merge, α′(β′) and β′(α′), each with
  // whether the Wellformedness Filter keeps it and why. The student strikes out
  // what the filter discards, on a worksheet that asks for that step.
  function slOrders(l, r) {
    return [[l, r], [r, l]].map(([f, a]) => {
      const one = slMergeOne(f, a);
      const text = (slCategory(f) === 'neg' ? '¬' : slShow(f)) + '(' + (slCategory(a) === 'neg' ? '¬' : slShow(a)) + ')';
      return { f: f.term, a: a.term, text, ok: !!one.ok, why: one.ok
        ? text + ' is well formed: ' + one.keeps + ', and ' + slShow(a) + ' is ' + slIsA(a) + '.' : one.reason };
    });
  }
  // S168: what is wrong with an answer to a step by Merge, PredCon or Conjunction.
  // `answer` is a term that reads and is not the translation; `parts` are the
  // daughters' meanings. Returns a sentence or two, or null where nothing is recognised.
  function slWhyNot(answer, entry, parts, set) {
    const flat = (s) => String(s).replace(/\s+/g, ''), same = (t, u) => flat(E.slToStr(t)) === flat(E.slToStr(u));
    const strange = [...E.freeVars(answer)].filter((v) => set.typeEnv[v] === undefined && E.slQuantLabel(v) === undefined);
    if (strange.length) {
      const near = strange.map((v) => [v, Object.keys(set.typeEnv).find((k) => k.toLowerCase() === v.toLowerCase())]).find((x) => x[1]);
      return near ? near[0] + ' is not a symbol of this worksheet. The symbol is ' + near[1] + '.' : strange[0] + ' is not a symbol of this worksheet. The Lexicon has the symbol for each word.';
    }
    const [l, r] = parts, both = slShow(l) + ' and ' + slShow(r);
    if (same(answer, l.term) || same(answer, r.term)) return 'That is the translation of one daughter. ' + entry.name + ' puts it together with the other: ' + both + '.';
    if (entry.key === 'merge') {
      const other = (entry.orders || []).find((o) => !o.ok && flat(E.slToStr(answer)) === flat(o.text));
      if (other) return other.why;
      const spine = (t) => { const out = []; while (t.t === 'app') { out.unshift(flat(E.slToStr(t.arg))); t = t.fn; } out.unshift(flat(E.slToStr(t))); return out; };
      const got = spine(answer), want = spine(entry.result.term);
      if (got.length === want.length && got.slice().sort().join('|') === want.slice().sort().join('|')) return 'The symbols are right and the order is not. The daughters translate as ' + both + '. Each stays whole, and one is written in front of the other: α′(β′).';
      if (answer.t === 'bin' && answer.op === '⊓') return 'The sign ⊓ joins two predicates, by PredCon. Merge writes one translation in front of the other: α′(β′).';
    }
    if (entry.key === 'predcon' && answer.t === 'app') return 'PredCon applies neither predicate to the other. It joins them with ⊓: (α′ ⊓ β′).';
    if (entry.key === 'predcon' && answer.t === 'bin' && answer.op === '∧') return 'The sign & joins two formulas. PredCon joins two predicates with ⊓: (α′ ⊓ β′).';
    if (entry.key === 'conj' && answer.t === 'bin' && answer.op === '⊓') return 'The sign ⊓ joins two predicates. Conjunction joins two formulas with &: (α′ & β′).';
    return null;
  }
  function slMergeOne(f, a) {
    const cf = slCategory(f), ca = slCategory(a);
    const need = (cf === 'pred1' || cf === 'pred2') ? 'a predicate combines with an individual constant or variable'
      : cf === 'quantifier' ? 'a quantifier takes a formula as its scope' : 'negation applies to a formula';
    const res = slMerge(f, a, true);
    return res.ok ? { ok: true, keeps: need } : res;
  }
  function slMerge(l, r, oneWay) {
    const why = [];
    for (const [f, a] of oneWay ? [[l, r]] : [[l, r], [r, l]]) {
      const cf = slCategory(f), ca = slCategory(a);
      if ((cf === 'pred1' || cf === 'pred2') && ca === 'term' && E.typeEqual(f.type.from, a.type, {})) {
        const raw = E.App(f.term, a.term);
        return { ok: true, term: raw, raw, type: f.type.to };
      }
      if (cf === 'neg' && ca === 'formula') { const raw = E.App(f.term, a.term); return { ok: true, term: norm(raw), raw, type: 't' }; }
      if (cf === 'quantifier' && ca === 'formula') {
        const u = f.term.arg.v, raw = E.App(f.term, E.Lam(u, a.term));
        return { ok: true, term: raw, raw, type: 't', binds: u, typed: true };
      }
      const need = (cf === 'pred1' || cf === 'pred2') ? 'a predicate combines with an individual constant or variable' + (ca === 'term' ? ' of its own sort' : '')
        : cf === 'quantifier' ? 'a quantifier takes a formula as its scope'
        : cf === 'neg' ? 'negation applies to a formula'
        : cf === 'det' ? 'a quantifier symbol enters a translation through IndexedDaughter'
        : (SL_CAT_NAME[cf] || 'this expression') + ' takes no argument';
      why.push(slShow(f) + '(' + slShow(a) + ') is not well formed: ' + need + ', and ' + slShow(a) + ' is ' + slIsA(a) + '.');
    }
    return { ok: false, reason: why.join(' ') };
  }
  function slPredCon(l, r) {
    if (slCategory(l) === 'pred1' && slCategory(r) === 'pred1' && E.typeEqual(l.type, r.type, {})) {
      const raw = E.Bin('⊓', l.term, r.term);
      return { ok: true, term: raw, raw, type: l.type };
    }
    return { ok: false, reason: '(' + slShow(l) + ' ⊓ ' + slShow(r) + ') is not well formed: ⊓ joins two one-place predicates, and the daughters are ' + slIsA(l) + ' and ' + slIsA(r) + '.' };
  }
  function slIndexedDaughter(l, r) {
    for (const [d, b] of [[l, r], [r, l]]) {
      if (d.index && slCategory(d) === 'det') {
        if (slCategory(b) !== 'pred1') return { ok: false, reason: 'The sister of the indexed daughter has to translate as a one-place predicate, and ' + slShow(b) + ' is ' + slIsA(b) + '.' };
        const u = d.index, raw = E.App(d.term, E.Lam(u, norm(E.App(b.term, E.Sym(u)))));
        return { ok: true, term: raw, raw, type: { from: b.type, to: 't' }, typed: true };
      }
    }
    return { ok: false, reason: 'Neither daughter is an indexed quantifier symbol.' };
  }
  // S166: the book writes (24) with Event, and translates statives with State ((47)–(49),
  // exercise (4.10)) with no rule of their own. A worksheet names the indices that are states.
  const slIsState = (set, u) => !!(set && set.config && Array.isArray(set.config.states) && set.config.states.includes(u));
  function slEvExist(l, r, set) {
    for (const [d, b] of [[l, r], [r, l]]) {
      // The rule is keyed to the event-existential head, written ∃ in the tree, and
      // not to a determiner that happens to translate as ∃ (a, some).
      if (d.index && d.word === '∃' && E.slIsQuantSym(d.term) && E.slQuantLabel(d.term.name) === '∃' && slCategory(b) === 'pred1') {
        const u = d.index;
        const raw = E.App(E.App(d.term, E.Lam(u, E.App(E.Sym(slIsState(set, u) ? 'State' : 'Event'), E.Sym(u)))), E.Lam(u, norm(E.App(b.term, E.Sym(u)))));
        return { ok: true, term: raw, raw, type: 't', typed: true };
      }
    }
    return { ok: false, reason: 'EvExist applies to the indexed ∃ that heads an event phrase and its sister, a one-place predicate.' };
  }

  // What a leaf is in an SL tree. Returns null for a leaf with no reading,
  // {marker} for "and" and for a relative pronoun, or a meaning record.
  function slLeaf(node, set) {
    const w = node.word || '';
    const varType = (u) => (set.typeEnv[u] !== undefined && set.constEnv[u] === undefined) ? set.typeEnv[u] : null;
    const whole = set.lex[w];
    if (whole && whole.kind === 'conjunction') return { marker: 'and' };
    const m = w.match(/^(.+)_([A-Za-z][A-Za-z0-9'’]*)$/);
    if (m && varType(m[2]) && set.lex[m[1]]) {
      const lx = set.lex[m[1]], u = m[2];
      if (lx.kind === 'pronoun') return { term: E.Sym(u), type: varType(u), rule: 'trace', sl: 'Pronoun', index: u };
      if (lx.kind === 'relative') return { marker: 'rel', index: u };
      if (lx.kind || !lx.term) return null;
      return { term: lx.term, type: lx.type, rule: 'lex', sl: slLexRule(lx), index: u, word: m[1] };
    }
    if (whole && !whole.kind && whole.term) return { term: whole.term, type: whole.type, rule: 'lex', sl: slLexRule(whole) };
    if (!whole && varType(w)) return { term: E.Sym(w), type: varType(w), rule: 'trace', sl: 'Variable' };
    return null;
  }
  // The book lists the determiners and not under SpecificVocab; the rest fall under Lexicon.
  const slLexRule = (lx) => (E.slIsQuantSym(lx.term) || E.slIsNeg(lx.term)) ? 'SpecificVocab' : 'Lexicon';
  function slUnreadLeaves(root, set) {
    const out = [];
    (function walkTree(n) { if (!n.children || n.children.length === 0) { if (n.word !== undefined && !slLeaf(n, set)) out.push(n.word); } else n.children.forEach(walkTree); })(root);
    return out;
  }

  // Every rule of the idiom at one node, each with ok and a result or a reason.
  // `meaningOf(child)` returns the child's meaning record, or null.
  function slRulesAt(node, set, meaningOf) {
    const kids = node.children || [];
    const info = kids.map((c) => ((!c.children || c.children.length === 0) ? slLeaf(c, set) : null));
    const hasAnd = info.some((x) => x && x.marker === 'and');
    const rel = info.find((x) => x && x.marker === 'rel') || null;
    const real = kids.filter((c, i) => !(info[i] && info[i].marker)).map(meaningOf);
    const ready = real.every((x) => x && x.term && x.type != null);
    const two = real.length === 2 && ready && !hasAnd && !rel;
    const out = [];
    const put = (key, res) => out.push(res.ok
      ? Object.assign({}, SL_RULES[key], { ok: true, typed: !!res.typed, binds: res.binds, raw: res.raw, result: { term: res.term, type: cleanType(res.type), raw: res.raw } })
      : Object.assign({}, SL_RULES[key], { ok: false, reason: res.reason }));
    const count = (n) => 'this node has ' + n + (hasAnd ? ', with and' : rel ? ', with a relative pronoun' : '') + '.';
    // A daughter with no translation stops every rule, whatever the shape of the node.
    const pending = { ok: false, reason: 'Every rule works on the translations of the daughters, and a daughter of this node has none.' };
    for (const [key, fn] of [['merge', slMerge], ['predcon', slPredCon], ['idx', slIndexedDaughter]]) {
      put(key, !ready ? pending : two ? fn(real[0], real[1]) : { ok: false, reason: SL_RULES[key].name + ' combines the translations of exactly two daughters; ' + count(real.length) });
    }
    put('conj', !ready ? pending : (hasAnd && real.length === 2)
      ? ((slCategory(real[0]) === 'formula' && slCategory(real[1]) === 'formula')
        ? { ok: true, term: E.Bin('∧', real[0].term, real[1].term), raw: E.Bin('∧', real[0].term, real[1].term), type: 't' }
        : { ok: false, reason: 'Conjunction joins two formulas, and the daughters are ' + slIsA(real[0]) + ' and ' + slIsA(real[1]) + '.' })
      : { ok: false, reason: 'Conjunction applies to a node with three daughters, one of them the word and.' });
    put('relpro', !ready ? pending : (rel && real.length === 1)
      ? (slCategory(real[0]) === 'formula'
        ? { ok: true, term: E.Lam(rel.index, real[0].term), raw: E.Lam(rel.index, real[0].term), type: { from: set.typeEnv[rel.index] || 'e', to: 't' }, typed: true }
        : { ok: false, reason: 'RelPro abstracts over a formula, and the sister of the relative pronoun is ' + slIsA(real[0]) + '.' })
      : { ok: false, reason: 'RelPro applies to a node whose daughters are an indexed relative pronoun and one other.' });
    put('evex', !ready ? pending : two ? slEvExist(real[0], real[1], set) : { ok: false, reason: 'EvExist combines exactly two daughters; ' + count(real.length) });
    if (two && !out[0].typed) out[0].orders = slOrders(real[0], real[1]);
    // Chapter 4 translates the event phrase by EvExist (24). Where that rule is
    // on and applies, IndexedDaughter would leave the sentence a quantifier with
    // no scope, so it is refused here, as the solver's order already has it.
    const evAt = out.find((r) => r.key === 'evex'), idxAt = out.find((r) => r.key === 'idx');
    if (set.config && set.config.evex && evAt && evAt.ok && idxAt && idxAt.ok) {
      out[out.indexOf(idxAt)] = Object.assign({}, SL_RULES.idx, { ok: false, reason: 'In chapter 4 an event phrase is translated by EvExist (24); IndexedDaughter would leave the sentence a quantifier with no scope.' });
    }
    const NN = { key: 'nn', name: 'Non-branching Node', abbr: 'NN', desc: 'A node with one daughter has that daughter’s translation.' };
    if (kids.length === 1 && ready && real.length === 1) out.push(Object.assign({}, NN, { ok: true, result: { term: real[0].term, type: real[0].type } }));
    else if (!ready) out.push(Object.assign({}, NN, pending));
    else out.push(Object.assign({}, NN, { ok: false, reason: 'Non-branching Node applies only to a node with exactly one daughter; this node has ' + kids.length + '.' }));
    return out;
  }
  /* ---- a formula of SL in words (S165) -------------------------------------
     From the lexicon entries' own `inWords`: "{2} visited {1}", where {1} is the
     argument written first. Where a predicate has none, there are no words. */
  const SL_WORDS = { Event: '{1} is an event', State: '{1} is a state' };
  const SL_Q_WORDS = { '∀': (u, a, b) => 'for every ' + u + ' such that ' + a + ', ' + b, '∃': (u, a, b) => 'for some ' + u + ' such that ' + a + ', ' + b,
    No: (u, a, b) => 'for no ' + u + ' such that ' + a + ', ' + b, The: (u, a, b) => 'for the one ' + u + ' such that ' + a + ', ' + b };
  function slWords(term, set) {
    const says = {};
    (set.lexList || []).forEach((e) => { if (e.inWords && e.term && e.term.t === 'sym') says[e.term.name] = e.inWords; });
    const say = (e) => {
      if (!e) return null;
      if (E.slIsQuantified(e)) {
        const q = SL_Q_WORDS[E.slQuantLabel(e.fn.fn.name)], a = say(e.fn.arg.body), u = e.fn.arg.v;
        const b = say(e.arg.v === u ? e.arg.body : E.normalize(E.App(e.arg, E.Sym(u))));
        return q && a && b ? q(u, a, b) : null;
      }
      if (e.t === 'not') { const a = say(e.e); return a && 'it is not the case that ' + a; }
      if (e.t === 'bin' && e.op === '∧') { const a = say(e.l), b = say(e.r); return a && b ? a + ' and ' + b : null; }
      if (e.t !== 'app') return null;
      const args = []; let h = e;
      while (h.t === 'app') { args.unshift(h.arg); h = h.fn; }
      if (h.t === 'bin' && h.op === '⊓' && args.length === 1) { const a = say(E.App(h.l, args[0])), b = say(E.App(h.r, args[0])); return a && b ? a + ' and ' + b : null; }
      if (h.t === 'lam') return say(E.normalize(e));
      const form = h.t === 'sym' ? says[h.name] || SL_WORDS[h.name] : null;
      if (!form || args.some((x) => x.t !== 'sym') || (form.match(/\{\d\}/g) || []).length !== args.length) return null;
      return form.replace(/\{(\d)\}/g, (m, i) => (args[i - 1] ? args[i - 1].name : m));
    };
    const out = set && set.idiom === 'aps' ? say(term) : null;
    // a variable keeps its small letter at the start
    return out ? (/^\p{Ll}\S/u.test(out) ? out[0].toUpperCase() + out.slice(1) : out) + '.' : null;
  }
  // The rule chooser for any worksheet. The default idiom keeps candidateRules,
  // with the index leaf of a λ-binder node left to the view as before.
  function candidateRulesFor(set, node, meaningOf) {
    if (set && set.idiom === 'aps') return slRulesAt(node, set, meaningOf);
    return candidateRules((node.children || []).filter((c) => !(c.word && /^\d+$/.test(c.word))).map(meaningOf));
  }

  // Auto-solver. Order matters in one place: where EvExist is enabled it wins at
  // an event phrase, as chapter 4 stipulates; chapter 5 withdraws the rule.
  const SL_SOLVE_ORDER = ['conj', 'relpro', 'evex', 'idx', 'merge', 'predcon', 'nn'];
  function solveTreeSL(root, set) {
    const result = {};
    const cfg = set.config || {};
    const on = (key) => key === 'nn' ? cfg.nn !== false : cfg[key] !== false && cfg[key] !== undefined;
    function solve(node) {
      if (!node.children || node.children.length === 0) {
        const m = slLeaf(node, set);
        if (m && !m.marker) result[node.id] = m;
        return m;
      }
      node.children.forEach(solve);
      const rules = slRulesAt(node, set, (c) => result[c.id] || null);
      for (const key of SL_SOLVE_ORDER) {
        const r = rules.find((x) => x.key === key);
        if (r && r.ok && on(key)) {
          const solved = { term: r.result.term, type: r.result.type, raw: r.raw, rule: r.abbr };
          if (r.typed) solved.typed = true;
          if (r.binds) solved.binds = r.binds;
          return (result[node.id] = solved);
        }
      }
      return null;
    }
    solve(root);
    return result;
  }

  // Quantifier Raising in the book's form (§3.3): a node with an indexed daughter
  // adjoins to a node that dominates it, and a copy of the index stays behind.
  function slIndexOf(node, set) {
    for (const c of (node.children || [])) {
      if (c.children && c.children.length) continue;
      const m = slLeaf(c, set);
      if (m && m.index && !m.marker && slCategory(m) === 'det') return m.index;
    }
    return null;
  }
  // S161: where EvExist is on (chapter 4) the event phrase has a rule of its own and stays
  const raisableSL = (node, set) => slIndexOf(node, set) !== null
    && !(set.config && set.config.evex && (node.children || []).some((c) => /^∃_/.test(c.word || '')));
  // A phrase with a copy of its index beside it is where it was raised to, by the
  // student or in the tree as it was given (S161).
  function raisedSL(root, node, set) {
    const p = findParentOf(root, node.id), u = slIndexOf(node, set);
    const copy = (n) => (n.children && n.children.length ? n.children.some(copy) : n.word === u);
    if (p && /^qradj-/.test(String(p.id)) && p.children[0].id === node.id) return true;   // also where a later raise took the copy with it
    return !!p && !!u && p.children.some((c) => c.id !== node.id && copy(c));
  }
  // The phrases of a tree that can still be raised, from the top down.
  function toRaiseSL(root, set) {
    const out = [];
    (function walkTree(n) { if (n !== root && n.children && n.children.length && raisableSL(n, set) && !raisedSL(root, n, set)) out.push(n); (n.children || []).forEach(walkTree); })(root);
    return out;
  }
  function landingSitesSL(root, nodeId) {
    const out = [];
    (function walkTree(n) { if (n.id !== nodeId && n.children && n.children.length && findNodeById(n, nodeId)) out.push(n); (n.children || []).forEach(walkTree); })(root);
    return out;
  }
  function applyQRSL(root, nodeId, siteId, set) {
    const tree = JSON.parse(JSON.stringify(root));
    const parent = findParentOf(tree, nodeId);
    if (!parent) throw new Error('the root cannot be raised');
    const at = parent.children.findIndex((c) => c.id === nodeId), moved = parent.children[at];
    const u = slIndexOf(moved, set);
    if (!u) throw new Error('only a node with an indexed daughter can be raised');
    const site = findNodeById(tree, siteId);
    if (!site || site.id === nodeId || !findNodeById(site, nodeId)) throw new Error('the landing site has to dominate the raised node');
    const k = (tree.__qrIndex || 0) + 1;
    parent.children[at] = { id: 'qrv-' + k, word: u, children: [] };
    const adjoined = { id: 'qradj-' + k, label: site.label || null, children: [moved, site] };
    const siteParent = findParentOf(tree, siteId);
    if (!siteParent) { adjoined.__qrIndex = k; return adjoined; }
    siteParent.children[siteParent.children.findIndex((c) => c.id === siteId)] = adjoined;
    tree.__qrIndex = k;
    return tree;
  }

  // "label: formula" → its two halves. In the aps notation the label ends at the
  // first colon outside square brackets, since every quantifier holds a colon.
  function splitTarget(str, notation) {
    const text = String(str || '');
    let at = -1;
    if (notation === 'aps') { let depth = 0; for (let i = 0; i < text.length; i++) { const c = text[i]; if (c === '[') depth++; else if (c === ']') depth--; else if (c === ':' && depth === 0) { at = i; break; } } }
    else at = text.indexOf(':');
    return at > -1 ? { label: text.slice(0, at).trim(), formula: text.slice(at + 1).trim() } : { label: '', formula: text.trim() };
  }

  // S111: a target as the grader reads it: { label, sublabel, formula, term, err }.
  // A label ends at the first colon, but in the H&K notation a formula may hold
  // one of its own (∃x[cat(x)] : ιx.cat(x), a presupposition and a value), so a
  // left half that is a formula with a binder or ∂ in it is not a label.
  function readTarget(set, str) {
    const notation = set && set.notation, text = String(str || '').trim();
    const read = (src) => parseIn(set, src);
    let label = '', formula = text;
    const sp = splitTarget(text, notation);
    if (notation === 'aps') { label = sp.label; formula = sp.formula; }
    else if (sp.label || text.indexOf(':') === 0) {
      const binds = /[λ∀∃ι]\s*[A-Za-z]|\b[LAEI][a-z]['’ 0-9]*\s*[.[]/.test(sp.label) || sp.label.indexOf('∂') !== -1;
      if (!(binds && read(sp.label).ok)) { label = sp.label; formula = sp.formula; }
    }
    const sub = label.match(/\((linear|inverse|bound|free|deictic|unbound)\)\s*$/i);
    const r = formula ? read(formula) : { ok: false, error: 'the meaning is missing' };
    return { label, sublabel: sub ? sub[1].toLowerCase() : '', formula, term: r.ok ? r.ast : null, err: r.ok ? null : r.error };
  }
  // S116: how a student's answer at a node stands to the meaning wanted there.
  // 'ok', 'reduce' (the meaning is right and a β-redex is left in the answer:
  // carrying out the reduction is the exercise) or 'no'.
  function judgeAnswer(answer, wanted) {
    // S155: where the engine has a presupposition, an answer may have it outside an
    // operator, as the engine does, or leave it where the reduction puts it.
    if (!E.equivACη(E.normalize(answer), wanted) && !(E.hasDef(wanted) && E.equivACη(E.normalize(E.presupposed(answer)), E.normalize(E.presupposed(wanted))))) return 'no';
    return E.isNormal(answer) ? 'ok' : 'reduce';
  }
  // Does a derived meaning meet a target? true, false, or 'target-error' when
  // the target itself is of no use (it does not parse, or does not normalise).
  function meetsTarget(term, target) {
    if (!target) return 'target-error';               // never silently passed
    try {
      const nD = E.normalizeInfo(term), nT = E.normalizeInfo(target);
      if (!nT.complete) return 'target-error';
      if (!nD.complete) return false;
      if (E.alphaEqualAC(nD.term, nT.term)) return true;
      // αβη + AC: also accept η-variants, e.g. ∗(λx.hobbit(x))(x) ≡ ∗hobbit(x)
      if (E.equivACη(term, target)) return true;
      // Fallback: compare canonical string forms (handles prettification
      // differences). LOAD-BEARING (W14, review 1.6): some equivalences are
      // caught ONLY here, so grading correctness is coupled to printer output:
      // any toStr/prettifyVars change can flip grades. The golden suite
      // regresses this; retiring it requires extending equivACη first.
      return E.toStr(E.prettifyVars(nD.term)) === E.toStr(E.prettifyVars(nT.term));
    } catch (e) { return false; }
  }

  // S115: the types the root of a finished derivation may have, as strings. A
  // sentence ends in type t; a phrase (*wizard who drinks*, *the cats*) ends in
  // the type of its target. Where no target gives a type, a phrase ends in the type
  // its tree has, unless the worksheet allows a closure shift (EC, Quantifier
  // Closure) there: then the derivation is waiting for that step.
  function rootTypes(set, problem, allow) {
    const out = ['t'];
    if (!set || set.idiom) return out;
    const add = (t) => { const s = t == null ? '' : E.typeToStr(t); if (s && out.indexOf(s) === -1) out.push(s); };
    const targets = (problem && problem.targets) || [];
    let typed = false;
    for (const str of targets) {
      let { term } = readTarget(set, str);
      while (term && term.t === 'def') term = term.e; // presupposition : value has the type of the value
      try { if (term) { add(inferType(term, set.typeEnv || {})); typed = true; } } catch (e) { /* no type of its own */ }
    }
    if (!typed && problem && problem.tree) {
      try {
        const root = parseTree(problem.tree), m = solveTree(root, set)[root.id];
        const on = (allow && allow.shift) || {};
        if (m && m.type != null && !applicableShifts(m.type).some((s) => s.group === 'Closure' && on[s.key])) add(m.type);
      } catch (e) { /* t alone */ }
    }
    return out;
  }

  /* ---- whole-file parser ------------------------------------------------ */
  // Dispatches on content: a leading "{" means the native COMPOSE JSON format;
  // anything else is parsed as the legacy Lambda-Calculator DSL.
  function parseFile(text, fallbackTitle, opts) {
    const collect = !!(opts && opts.collect);
    const t = (text || '').trim();
    // S91: the Lambda Calculator's binary saved-work file is not an exercise file
    if (t.slice(0, 12) === 'LAMBDA-UPENN') {
      if (collect) return { set: null, diagnostics: [{ level: 'error', path: '', message: LBD_MESSAGE }] };
      throw new Error(LBD_MESSAGE);
    }
    if (t.charAt(0) === '{') {
      if (collect) {
        // Diagnostics mode (W13a): JSON is the only hosted format — report
        // instead of silently falling back to the legacy DSL parser.
        let obj;
        try { obj = JSON.parse(t); }
        catch (e) { return { set: null, diagnostics: [{ level: 'error', path: '', message: 'not valid JSON: ' + e.message }] }; }
        try { return parseJSON(obj, fallbackTitle, opts); }
        catch (e) { return { set: null, diagnostics: [{ level: 'error', path: '', message: 'worksheet failed to parse: ' + e.message }] }; }
      }
      try { return parseJSON(JSON.parse(t), fallbackTitle); }
      catch (e) { /* not valid JSON — fall through to the legacy DSL parser */ }
    }
    if (collect) {
      const set = parseDSL(text, fallbackTitle);
      return { set, diagnostics: [{ level: 'warn', path: '', message: 'legacy DSL input — hosted uploads accept the JSON worksheet format only' }] };
    }
    return parseDSL(text, fallbackTitle);
  }

  // Build a normalized "allowed"-style config object from a JSON `rules` block.
  // `contentHay` (S14.2) is a string of the worksheet's actual content
  // (lexicon + exercises) used to INFER operator availability when the file
  // does not configure it — so students only see mereology / presupposition
  // palette keys on worksheets that actually use those symbols.
  function rulesToConfig(r, contentHay, idiom) {
    r = r || {};
    const comp = r.composition || {};
    if (idiom === 'aps') {
      // The idiom has its own inventory. The keys of the default idiom are
      // switched off so no view offers FA or PM on an SL tree.
      const base = rulesToConfig({ quantifierRaising: r.quantifierRaising, autoResolveNonBranching: r.autoResolveNonBranching,
        operators: { star: false, oplus: false, leq: false, partial: false, top: false, bot: false } }, '');
      return Object.assign(base, { idiom: 'aps', fa: false, pm: false, pa: false, ifa: false, mereology: false, presup: false,
        merge: comp.merge !== false, predcon: comp.predCon !== false, idx: comp.indexedDaughter !== false,
        conj: comp.conjunction !== false, relpro: !!comp.relPro, evex: !!comp.evExist,
        writeOut: Array.isArray(r.writeOut) ? r.writeOut.map(String) : !!r.writeOut,   // S168: true, or the ids of groups
        states: Array.isArray(r.stateIndices) ? r.stateIndices.map(String) : [],   // S166
        filter: Array.isArray(r.wellformednessFilter) ? r.wellformednessFilter.map(String) : !!r.wellformednessFilter });   // S165: true, or the ids of groups
    }
    const shiftKeys = Array.isArray(r.typeShifts) ? r.typeShifts : [];
    const shift = {};
    for (const s of SHIFTERS) shift[s.key] = shiftKeys.includes(s.key);
    return {
      fa: comp.functionApplication !== false,
      pm: !!comp.predicateModification,
      nn: comp.nonBranchingNodes !== false,
      pa: !!comp.predicateAbstraction,
      ifa: !!comp.intensionalFunctionApplication,
      efa: !!comp.extensionalizingFunctionApplication,
      shift,
      qr: !!r.quantifierRaising,
      autoNN: !!r.autoResolveNonBranching,
      mereology: r.mereologyOperators !== false,
      presup: r.presuppositionOperators !== false,
      ops: (function () {
        // Per-operator gating (S14.2 semantics). Priority:
        //   1. `operators:{…}` — authoritative per key;
        //   2. the legacy grouped flags (mereologyOperators /
        //      presuppositionOperators) when EXPLICITLY set;
        //   3. otherwise INFERRED: a group is on iff the worksheet's own
        //      content (lexicon/exercises) uses one of its symbols, so bare
        //      FA worksheets don't show ∗⊕≤ / ∂⊤⊥ palette keys to students.
        const o = (r.operators && typeof r.operators === 'object') ? r.operators : null;
        const hay = String(contentHay || '');
        const merExplicit = r.mereologyOperators !== undefined;
        const preExplicit = r.presuppositionOperators !== undefined;
        const mer = merExplicit ? r.mereologyOperators !== false
          : /[∗⊕≤]|\\star|\\oplus|\bleq\b/.test(hay);
        const pre = preExplicit ? r.presuppositionOperators !== false
          : /[∂⊤⊥]|\\partial|\\top|\\bot/.test(hay);
        const pick = (k, grp) => o && o[k] !== undefined ? o[k] !== false : grp;
        return {
          star:    pick('star', mer),
          oplus:   pick('oplus', mer),
          leq:     pick('leq', mer),
          partial: pick('partial', pre),
          top:     pick('top', pre),
          bot:     pick('bot', pre),
        };
      })(),
    };
  }

  /**
   * Parsed-set shape (W14 documentation):
   * @typedef {{id:string, title:string, subtitle:string, notation:'cc'|'hk',
   *   typeEnv:Object, constEnv:Object, lex:Object, lexList:Array, rules:string[],
   *   multiLetter:boolean, groups:Group[], displayHints:Object, config?:Object,
   *   reading?:{format:string, markdown:string}}} ParsedSet
   * @typedef {{id:string, kind:'tree', title:string, directions:string, problems:Problem[]}} Group
   * @typedef {{id:string, kind:'tree', tree:string, gloss:string, expected:string,
   *   note:string, section:string, hints?:string[], targetsMode?:'any', targetsShown?:'count', targetsRoutes?:'both', targets?:string[]}} Problem
   */
  // Native COMPOSE exercise format (JSON). See FORMAT.md and
  // schemas/compose.schema.json. Second use: opts = { collect: true } turns on
  // diagnostics mode (W13a) — the return value becomes { set, diagnostics }
  // where diagnostics is [{ level: 'error'|'warn', path, message }]. Runtime
  // callers (no opts) get exactly the historical lenient behaviour.
  const STABLE_ID_RE = /^[A-Za-z0-9_-]{1,32}$/;
  function parseJSON(obj, fallbackTitle, opts) {
    const collect = !!(opts && opts.collect);
    const diagnostics = collect ? [] : null;
    const diag = (level, path, message) => { if (collect) diagnostics.push({ level, path, message }); };

    // --- version enforcement (W13b): additive changes keep compose: 1;
    // breaking changes bump it and ship a migration. ---
    if (obj.compose !== 1) {
      const msg = obj.compose === undefined
        ? 'missing "compose" version field (expected compose: 1)'
        : 'unsupported worksheet version compose: ' + JSON.stringify(obj.compose) + ' (this app understands version 1)';
      if (collect) diag('error', 'compose', msg);
      else if (typeof console !== 'undefined' && console.warn) console.warn('COMPOSE: ' + msg);
    }

    const set = { id: obj.id || '', subtitle: obj.subtitle || '', title: obj.title || fallbackTitle || '',
      notation: obj.notation || 'cc',
      typeEnv: {}, constEnv: {}, lex: {}, lexList: [], rules: [], multiLetter: true, groups: [], displayHints: {} };

    // --- idiom (S86): which rules compose the trees and which logic is read and
    // printed. Absent means the default idiom, FA / PM / NN / PA / IFA over λ-terms.
    if (obj.idiom !== undefined && obj.idiom !== 'aps') diag('error', 'idiom', 'unknown idiom ' + JSON.stringify(obj.idiom) + ' (this app understands "aps")');
    if (obj.idiom === 'aps') { set.idiom = 'aps'; set.notation = 'aps'; }

    // --- domain declarations ---
    const dom = obj.domain || {};
    set.multiLetter = dom.multiLetterNames !== false;
    const applyDecls = (map, isConst, dpath) => {
      for (const typeStr in (map || {})) {
        let ty; try { ty = E.parseType(String(typeStr).replace(/⟨/g, '<').replace(/⟩/g, '>').trim()); }
        catch (e) { diag('warn', dpath + '["' + typeStr + '"]', 'unparseable type — declaration skipped'); continue; }
        if (containsProd(ty)) { diag('warn', dpath + '["' + typeStr + '"]', 'product types are not supported in declarations — skipped (left to inference)'); continue; }
        for (const sym of expandList(map[typeStr])) { set.typeEnv[sym] = ty; if (isConst) set.constEnv[sym] = ty; }
      }
    };
    applyDecls(dom.constants, true, 'domain.constants');
    applyDecls(dom.variables, false, 'domain.variables');

    // --- lexicon ---
    (obj.lexicon || []).forEach((e, li) => {
      if (e.den !== undefined) diag('warn', 'lexicon[' + li + '].den', 'deprecated field alias — use "denotation"');
      if (e.display !== undefined) diag('warn', 'lexicon[' + li + '].display', 'deprecated field alias — use "displayAs"');
      if (e.word !== undefined && e.words === undefined) diag('warn', 'lexicon[' + li + '].word', 'deprecated field alias — use "words" (array)');
      const words = Array.isArray(e.words) ? e.words.map((w) => String(w).trim()).filter(Boolean)
        : String(e.words || e.word || '').split(',').map((w) => w.trim()).filter(Boolean);
      const src = String(e.denotation || e.den || '').trim();
      const display = e.displayAs || e.display || null;
      if (display) for (const w of words) set.displayHints[w] = display;
      // S86: in the aps idiom a pronoun, a relative pronoun and "and" have no
      // translation of their own; the rules Pronoun, RelPro and Conjunction use them.
      if (e.kind !== undefined) {
        if (set.idiom !== 'aps') diag('warn', 'lexicon[' + li + '].kind', '"kind" is read only in the aps idiom');
        else if (SL_KINDS.indexOf(e.kind) === -1) diag('error', 'lexicon[' + li + '].kind', 'unknown kind ' + JSON.stringify(e.kind) + ' (pronoun, relative, conjunction)');
        else {
          if (src) diag('warn', 'lexicon[' + li + '].denotation', (words.join(', ') || '(no words)') + ': an entry with a kind has no translation; the denotation is ignored');
          const kentry = { words, src: '', term: null, type: null, err: null, hint: display, kind: e.kind };
          set.lexList.push(kentry);
          for (const w of words) set.lex[w] = kentry;
          return;
        }
      }
      let term = null, type = null, err = null;
      const pr = E.tryParse(src, set.notation);
      if (pr.ok) { term = pr.ast; try { type = inferType(term, set.typeEnv); } catch (ex) { err = ex.message; } }
      else err = pr.error;
      if (!err && set.idiom === 'aps') {
        // A category of SL comes from a declared type, so every symbol must be declared.
        if (term.t === 'sym' && E.slQuantLabel(term.name) === undefined && set.typeEnv[term.name] === undefined) err = 'undeclared symbol ' + term.name + ': declare it in domain.constants (its type gives its category)';
        else if (!slCategory({ term, type })) err = 'not a symbol of SL: ' + E.slToStr(term) + ' has type ' + E.typeToStr(type);
      }
      if (err) diag('error', 'lexicon[' + li + '].denotation', (words.join(', ') || '(no words)') + ': ' + err);
      const entry = { words, src, term, type, err, hint: display };
      // S109: an entry the student writes; the denotation is the answer key.
      if (e.studentWrites !== undefined && e.studentWrites !== false) {
        const at = 'lexicon[' + li + '].studentWrites', who = words.join(', ') || '(no words)';
        if (e.studentWrites !== true) diag('error', at, who + ': "studentWrites" is true or false');
        else if (set.idiom === 'aps') diag('warn', at, who + ': "studentWrites" is not read in the aps idiom; the entry is given');
        else if (!err) entry.studentWrites = true;
      }
      // S165: how the predicate reads in a sentence, for `slWords`
      if (e.inWords !== undefined) {
        if (set.idiom === 'aps' && typeof e.inWords === 'string' && /\{1\}/.test(e.inWords)) entry.inWords = e.inWords;
        else diag('warn', 'lexicon[' + li + '].inWords', (words.join(', ') || '(no words)') + ': "inWords" is a phrase with {1} in it, for the first argument, on a worksheet of the aps idiom');
      }
      set.lexList.push(entry);
      for (const w of words) set.lex[w] = entry;
    });

    // --- rule configuration (composition rules, type-shifts, behaviour) ---
    set.config = rulesToConfig(obj.rules, JSON.stringify(obj.lexicon || []) + JSON.stringify(obj.exercises || []) + JSON.stringify(obj.domain || {}), set.idiom);
    // mirror the enabled composition rules into the legacy `rules` name list
    const comp = (obj.rules && obj.rules.composition) || {};
    if (set.idiom === 'aps') {
      for (const k of SL_RULE_ORDER) if (set.config[k]) set.rules.push(SL_RULES[k].name.toLowerCase());
      if (comp.nonBranchingNodes !== false) set.rules.push('non-branching nodes');
    } else {
    if (comp.functionApplication !== false) set.rules.push('function application');
    if (comp.predicateModification) set.rules.push('predicate modification');
    if (comp.nonBranchingNodes !== false) set.rules.push('non-branching nodes');
    if (comp.predicateAbstraction) set.rules.push('predicate abstraction');
    if (comp.intensionalFunctionApplication) set.rules.push('intensional function application');
    if (comp.extensionalizingFunctionApplication) set.rules.push('extensionalizing function application');
    }

    // --- exercises (every exercise is a tree; no kind needed) ---
    // Stable ids (W13c): an optional "id" on each exercise (group) and each
    // derivation (item) is preferred over the positional fallback, so progress
    // keys survive reordering. An item's id gets an 'i-' prefix, which keeps it
    // apart from the keys by place, g{i}p{j}. S134: an id that has the form of a
    // key by place in its own exercise ("g0p2" in "g0") is that key. So an item
    // that had no id can be given the key it always had, and saved work stays.
    // An item or exercise with no id never takes a key that is written out.
    const idIn = (x) => x && typeof x.id === 'string' && STABLE_ID_RE.test(x.id) ? x.id : null;
    const byPlace = (stem, i, taken) => { let n = i; while (taken.has(stem + n)) n++; taken.add(stem + n); return stem + n; };
    const itemKey = (gid, iid) => iid.startsWith(gid + 'p') && /^\d+$/.test(iid.slice(gid.length + 1)) ? iid : 'i-' + iid;
    const groupKeys = new Set((obj.exercises || []).map(idIn).filter(Boolean)), seenGroups = new Set();
    (obj.exercises || []).forEach((g, gi) => {
      const gpath = 'exercises[' + gi + ']';
      if (g.directions !== undefined && g.instructions === undefined) diag('warn', gpath + '.directions', 'deprecated field alias — use "instructions"');
      let gid = null;
      if (g.id !== undefined) {
        if (typeof g.id === 'string' && STABLE_ID_RE.test(g.id)) gid = g.id;
        else diag('warn', gpath + '.id', 'invalid id (allowed: 1–32 chars of A–Z a–z 0–9 _ -) — positional fallback used');
      } else diag('warn', gpath, 'missing stable id — inserting or reordering exercises will scramble saved student progress');
      if (gid && seenGroups.has(gid)) diag('warn', gpath + '.id', 'the id "' + gid + '" is used twice — saved progress of the two exercises would be mixed up');
      if (gid) seenGroups.add(gid);
      const group = { id: gid || byPlace('g', gi, groupKeys), kind: 'tree', title: g.title || '', directions: g.instructions || g.directions || '', problems: [] };
      const rawItems = g.derivations || g.items || g.trees || [];
      if (!g.derivations && !g.items && g.trees) diag('warn', gpath + '.trees', 'deprecated field alias — use "derivations"');
      const itemKeys = new Set(rawItems.map(idIn).filter(Boolean).map((x) => itemKey(group.id, x))), seenItems = new Set();
      rawItems.forEach((item, pi) => {
        const ipath = gpath + '.derivations[' + pi + ']';
        if (item.target !== undefined && item.targets === undefined) diag('warn', ipath + '.target', 'deprecated field alias — use "targets" (array)');
        let iid = null;
        if (item.id !== undefined) {
          if (typeof item.id === 'string' && STABLE_ID_RE.test(item.id)) iid = item.id;
          else diag('warn', ipath + '.id', 'invalid id (allowed: 1–32 chars of A–Z a–z 0–9 _ -) — positional fallback used');
        } else diag('warn', ipath, 'missing stable id — inserting or reordering derivations will scramble saved student progress');
        if (iid && seenItems.has(iid)) diag('warn', ipath + '.id', 'the id "' + iid + '" is used twice in this exercise — saved progress of the two derivations would be mixed up');
        if (iid) seenItems.add(iid);
        if (item.targetsShown !== undefined && item.targetsShown !== 'names' && item.targetsShown !== 'count') diag('warn', ipath + '.targetsShown', 'must be "names" or "count"; read as "names"');
        if (item.targetsRoutes !== undefined && item.targetsRoutes !== 'any' && item.targetsRoutes !== 'both') diag('warn', ipath + '.targetsRoutes', 'must be "any" or "both"; read as "any"');
        const tgts = Array.isArray(item.targets) ? item.targets.filter(Boolean) : (item.target ? [item.target] : []);
        if (collect) {
          const treeSrc = String(item.tree || '').trim();
          if (!treeSrc) diag('error', ipath + '.tree', 'missing tree');
          else {
            try {
              const troot = parseTree(treeSrc);
              if (set.idiom === 'aps') for (const bad of slUnreadLeaves(troot, set)) diag('error', ipath + '.tree', 'leaf "' + bad + '" has no translation: it is not in the lexicon, not a declared variable, and not a lexicon word with a declared variable as its index');
              for (const x of typedLeafIssues(set, troot)) diag('error', ipath + '.tree', x.msg.replace(/`/g, ''));
            } catch (ex) { diag('error', ipath + '.tree', 'tree does not parse: ' + ex.message); }
          }
          tgts.forEach((ts, ti) => {
            const r = readTarget(set, ts);
            if (!r.term) diag('error', ipath + '.targets[' + ti + ']', 'target does not parse — the grader could not check answers against it: ' + (r.err || ''));
          });
        }
        group.problems.push({ id: iid ? itemKey(group.id, iid) : byPlace(group.id + 'p', pi, itemKeys), kind: 'tree', tree: String(item.tree || '').trim(),
          gloss: item.sentence || item.instructions || item.gloss || '',
          expected: item.expected || '', note: item.note || '',
          section: (item.reading && item.reading.section) || item.section || '',
          hints: Array.isArray(item.hints) ? item.hints.filter((h) => typeof h === 'string' && h.trim()) : undefined,
          targetsMode: item.targetsMode === 'any' ? 'any' : undefined,
          // S113: what a student sees of the readings to find, and how each is derived
          targetsShown: item.targetsShown === 'count' ? 'count' : undefined,
          targetsRoutes: item.targetsRoutes === 'both' ? 'both' : undefined,
          // S91: the author's mark for a structure designed not to compose
          composes: item.composes === false ? false : undefined,
          targets: tgts.length ? tgts : undefined });
      });
      set.groups.push(group);
    });

    // S166: an index of states is a declared variable, and State a declared predicate
    if (set.idiom === 'aps') (set.config.states || []).forEach((u) => {
      if (set.typeEnv[u] === undefined || set.constEnv[u] !== undefined) diag('error', 'rules.stateIndices', '"' + u + '" is not a declared variable');
      else if (set.typeEnv.State === undefined) diag('error', 'rules.stateIndices', 'declare State, a one-place predicate, in domain.constants');
    });
    // S165: a group the filter's step is asked for in has to be there
    // (the mark is on the exercise: an id is one of its own group only)
    const outs = set.config && set.idiom === 'aps' && set.config.writeOut;   // S168
    if (outs) set.groups.forEach((g) => { if (outs === true || outs.includes(g.id)) g.problems.forEach((p) => { p.writeOut = true; }); });
    if (Array.isArray(outs)) outs.forEach((id) => {
      if (!set.groups.some((g) => g.id === id)) diag('warn', 'rules.writeOut', 'no group of exercises has the id "' + id + '"');
    });
    const asks = set.config && set.config.filter;
    if (asks) set.groups.forEach((g) => { if (asks === true || asks.includes(g.id)) g.problems.forEach((p) => { p.filter = true; }); });
    if (Array.isArray(asks)) asks.forEach((id) => {
      if (!set.groups.some((g) => g.id === id)) diag('warn', 'rules.wellformednessFilter', 'no group of exercises has the id "' + id + '"');
    });

    // --- reading companion (LaTeX-flavoured notes embedded in the set; S14) ---
    if (obj.reading && typeof obj.reading.markdown === 'string') {
      set.reading = { format: obj.reading.format || 'latex', markdown: obj.reading.markdown };
    }

    if (!set.title) set.title = set.id || 'Exercise set';
    return collect ? { set, diagnostics } : set;
  }

  /* ---- Lambda Calculator files (S91) ------------------------------------ */
  // The plain-text exercise format of the Lambda Calculator (Champollion,
  // Tauberer & Romero 2007), as its wiki states it (nyusemantics/
  // LambdaCalculatorPublic, "Exercise File Format"): typing conventions,
  // lexical entries, rule directives and three kinds of exercise (semantic
  // types, lambda conversion, tree). A set read from one has syntax 'lc', and
  // its expressions, entries written in its trees and the answers typed in it
  // are read by the engine's Lambda Calculator reader (parseIn). COMPOSE adds
  // a `target` directive (a target formula for the next tree).
  const LC_DEFAULT_TYPES = [['e', 'a-e', true], ['<e,t>', 'P-Q', true], ['<e*e,t>', 'R-S', true], ['e', 'u-z', false], ['<e,t>', 'U-Z', false]];
  const LC_DIRECTIVE = /^(constants|variables|define|use rule|multiple letter|single letter|points per exercise|exercise|title|directions|instructions|target)\b/i;
  const LBD_MESSAGE = 'This is a Lambda Calculator saved-work file (.lbd), which keeps a student\u2019s answers in that program\u2019s own binary format. COMPOSE opens the Lambda Calculator\u2019s plain-text exercise files (.txt).';
  const lcOpts = (set) => (isLC(set) ? { syntax: 'lc', single: !!set.singleLetter } : undefined);
  // Read an expression the way the worksheet reads it (its notation, and the
  // Lambda Calculator's conventions for a set read from one of its files).
  function parseIn(set, src) { return E.tryParse(src, set ? set.notation : undefined, lcOpts(set)); }
  // Print a term so that the worksheet's reader reads it back.
  function printIn(set, term) { const s = E.toStr(term, -1, set ? set.notation : undefined); return isLC(set) ? E.lcEscape(s) : s; }
  const SUB_DIGITS = '₀₁₂₃₄₅₆₇₈₉', SUP_DIGITS = '⁰¹²³⁴⁵⁶⁷⁸⁹';
  // a tree line: Greek names, and a label's _1 and ^0 shown as subscript and superscript
  const lcTreeLine = (str) => E.lcGreek(str).replace(/\[\.([^\s\[\]]+)/g, (m, lab) => '[.' + lab
    .replace(/_(\d+)/g, (x, d) => d.split('').map((c) => SUB_DIGITS[+c]).join(''))
    .replace(/\^(\d+)/g, (x, d) => d.split('').map((c) => SUP_DIGITS[+c]).join('')));
  function parseDSL(text, fallbackTitle) {
    const set = { id: '', subtitle: '', title: '', typeEnv: {}, constEnv: {}, lex: {}, lexList: [], lexAlts: {},
      rules: [], multiLetter: false, singleLetter: false, groups: [], displayHints: {}, syntax: 'lc' };
    // old Mac files end their lines with a bare CR
    const lines = text.split(/\r\n|\r|\n/);
    let group = null, pendingInstr = null, pendingTargets = [], seenContent = false, points = null, declared = false;

    const setType = (typeStr, listStr, hint, isConst) => {
      let t; try { t = E.lcCurry(E.parseType(typeStr.replace(/⟨/g, '<').replace(/⟩/g, '>').trim())); } catch (e) { return; }
      if (t == null) return;
      for (const sym of expandList(listStr)) { set.typeEnv[sym] = t; if (isConst) set.constEnv[sym] = t; if (hint) set.displayHints[sym] = hint; }
    };
    // The default typing conventions hold until the file declares its own.
    for (const [ty, list, isConst] of LC_DEFAULT_TYPES) setType(ty, list, null, isConst);
    // Directions and instructions may hold Greek names and {expressions}, shown in the notation.
    const lcText = (str) => E.lcGreek(str).replace(/\{([^{}]+)\}/g, (m, src) => { const pr = parseIn(set, src); return pr.ok ? E.toStr(pr.ast) : src; });

    for (let raw of lines) {
      const line = raw.replace(/\s+$/, '');
      const trimmed = line.trim();
      if (!trimmed) continue;
      if (trimmed.startsWith('#')) continue;

      // the title (and a COMPOSE subtitle): the content lines before any directive
      if (!seenContent && !LC_DIRECTIVE.test(trimmed) && trimmed[0] !== '[') {
        if (!set.id) { set.id = trimmed; continue; }
        if (!set.subtitle && !group) { set.subtitle = trimmed; continue; }
      }

      let m;
      if ((m = trimmed.match(/^(constants|variables) of type\s+(.+?)\s*:\s*(.*)$/i))) {
        seenContent = true;
        if (!declared) { set.typeEnv = {}; set.constEnv = {}; declared = true; }   // the first declaration clears the defaults
        let listPart = m[3], hint = null;
        const hm = listPart.match(/;\s*display as:\s*(.+)$/i);
        if (hm) { hint = hm[1].trim(); listPart = listPart.slice(0, hm.index); }
        setType(m[2], listPart, hint, m[1].toLowerCase() === 'constants');
        continue;
      }
      if (/^multiple letter identifiers\b/i.test(trimmed)) { set.multiLetter = true; set.singleLetter = false; seenContent = true; continue; }
      if (/^single letter identifiers\b/i.test(trimmed)) { set.singleLetter = true; set.multiLetter = false; seenContent = true; continue; }
      if ((m = trimmed.match(/^points per exercise\b\s*(.*)$/i))) { const n = parseFloat(m[1]); points = isFinite(n) ? n : null; seenContent = true; continue; }
      if ((m = trimmed.match(/^use rule\s+(.+)$/i))) { set.rules.push(m[1].trim().toLowerCase()); seenContent = true; continue; }
      if ((m = trimmed.match(/^define\s+(.+?)\s*:\s*(.+)$/i))) {
        seenContent = true;
        const words = m[1].split(',').map((w) => E.lcGreek(w.trim())).filter(Boolean);
        const src = m[2].trim();
        let term = null, type = null, err = null;
        const pr = parseIn(set, src);
        if (pr.ok) { term = pr.ast; try { type = inferType(term, set.typeEnv, { lc: true }); } catch (e) { err = e.message; } }
        else err = pr.error;
        const entry = { words, src, term, type, err, hint: set.displayHints[words[0]] || null };
        set.lexList.push(entry);
        // A word may have several entries; the student chooses at the leaf.
        for (const w of words) { (set.lexAlts[w] = set.lexAlts[w] || []).push(entry); if (!set.lex[w]) set.lex[w] = entry; }
        continue;
      }
      if ((m = trimmed.match(/^exercise\s+(.+)$/i))) {
        seenContent = true;
        const kindRaw = m[1].trim().toLowerCase();
        const kind = kindRaw.startsWith('semantic') ? 'types' : kindRaw.startsWith('lambda') ? 'conversion' : 'tree';
        group = { id: 'g' + set.groups.length, kind, title: '', directions: '', problems: [] };
        set.groups.push(group); pendingInstr = null; pendingTargets = [];
        continue;
      }
      if ((m = trimmed.match(/^title\b\s*(.*)$/i))) { if (group && m[1].trim()) group.title = E.lcGreek(m[1].trim()); seenContent = true; continue; }
      // directions and instructions run over as many lines as repeat the directive
      if ((m = trimmed.match(/^directions\b\s*(.*)$/i))) { if (group && m[1].trim()) group.directions = (group.directions ? group.directions + ' ' : '') + m[1].trim(); seenContent = true; continue; }
      if ((m = trimmed.match(/^instructions\b\s*(.*)$/i))) { if (m[1].trim()) pendingInstr = (pendingInstr ? pendingInstr + ' ' : '') + m[1].trim(); seenContent = true; continue; }
      if ((m = trimmed.match(/^target\s+(.+)$/i))) { (pendingTargets = pendingTargets || []).push(m[1].trim()); seenContent = true; continue; }

      // otherwise: a problem line in the current group (a bracketed line is a
      // tree only in a tree exercise; a conversion exercise often starts with [)
      if (group) {
        seenContent = true;
        const base = { id: group.id + 'p' + group.problems.length, gloss: pendingInstr ? lcText(pendingInstr) : '' };
        if (points != null) base.points = points;
        if (group.kind === 'tree') {
          group.problems.push(Object.assign(base, { kind: 'tree', tree: lcTreeLine(trimmed), targets: pendingTargets && pendingTargets.length ? [...pendingTargets] : undefined }));
        } else if (group.kind === 'types') {
          const pr = parseIn(set, trimmed);
          let ans = null, err = pr.ok ? null : pr.error;
          if (pr.ok) { try { ans = inferType(pr.ast, set.typeEnv, { lc: true }); } catch (e) { err = e.message; } }
          group.problems.push(Object.assign(base, { kind: 'types', src: trimmed, answerType: ans, err }));
        } else {
          const pr = parseIn(set, trimmed);
          group.problems.push(Object.assign(base, { kind: 'conversion', src: trimmed, err: pr.ok ? null : pr.error }));
        }
        pendingInstr = null; pendingTargets = [];
      }
    }
    for (const g of set.groups) g.directions = lcText(g.directions);
    set.title = set.id || fallbackTitle || 'Exercise set';
    // The rules the file allows (all but Function Composition when it names none)
    const has = (re) => set.rules.some((r) => re.test(r));
    const named = set.rules.length > 0;
    set.config = Object.assign(rulesToConfig({ composition: {
      functionApplication: !named || has(/^function application/),
      predicateModification: !named || has(/predicate modification/),
      nonBranchingNodes: !named || has(/non-?branching/),
      predicateAbstraction: !named || has(/lambda abstraction|predicate abstraction/),
      intensionalFunctionApplication: !named || has(/intensional function application/),
    } }, E.lcToUnicode(text)), { fc: has(/function composition/) });
    return set;
  }

  /* ---- answers to type and conversion exercises (S91) ------------------- */
  // A type the student typed: <e,t>, et, ⟨e,t⟩, <'a,t>, e*e. Returns the type or null.
  function readType(str) {
    const src = String(str || '').trim().replace(/⟨/g, '<').replace(/⟩/g, '>').replace(/×/g, '*');
    if (!src) return null;
    try {
      const t = E.parseType(src);
      if (t == null) return null;
      // the whole string has to be one type: printing it back must account for every letter
      const letters = (x) => (x.replace(/[^A-Za-z]/g, ''));
      const back = (u) => (typeof u === 'string' ? u : u.var ? u.var : u.prod ? back(u.prod[0]) + back(u.prod[1]) : back(u.from) + back(u.to));
      return letters(back(t)) === letters(src) ? t : null;
    } catch (e) { return null; }
  }
  // Types equal up to a one-to-one renaming of their type variables.
  function typeAlphaEqual(a, b, m1 = {}, m2 = {}) {
    if (a == null || b == null) return false;
    if (typeof a === 'string' || typeof b === 'string') return a === b;
    if (a.var || b.var) {
      if (!a.var || !b.var) return false;
      if (m1[a.var] === undefined && m2[b.var] === undefined) { m1[a.var] = b.var; m2[b.var] = a.var; return true; }
      return m1[a.var] === b.var && m2[b.var] === a.var;
    }
    if (a.prod || b.prod) return !!(a.prod && b.prod) && typeAlphaEqual(a.prod[0], b.prod[0], m1, m2) && typeAlphaEqual(a.prod[1], b.prod[1], m1, m2);
    return isFun(a) && isFun(b) && typeAlphaEqual(a.from, b.from, m1, m2) && typeAlphaEqual(a.to, b.to, m1, m2);
  }
  // One step of a lambda-conversion exercise, done as the Lambda Calculator
  // asks: one conversion at a time, and an alphabetic variant first wherever a
  // conversion would capture a variable. `current` is the expression reached,
  // `answer` the student's next expression. Returns {ok, kind, msg[, done]}:
  //   kind 'step'    one conversion of a redex
  //   kind 'variant' an alphabetic variant that a capturing redex needs
  //   kind 'same'    the expression unchanged, where it has no redex
  function conversionStep(current, answer) {
    const redexes = E.redexPaths(current);
    if (!redexes.length) {
      if (E.alphaEqual(answer, current)) return { ok: true, kind: 'same', done: true, msg: 'Correct. No lambda conversion applies to this expression.' };
      return { ok: false, msg: 'No lambda conversion applies to this expression; enter it as it stands.' };
    }
    let capturing = false;
    for (const path of redexes) {
      const redex = E.nodeAt(current, path);
      const captures = E.betaCaptures(redex);
      if (captures) capturing = true;
      const reduced = E.reduceAt(current, path);
      if (E.alphaEqual(answer, reduced)) {
        if (captures) return { ok: false, msg: 'This conversion would capture a variable. First enter an alphabetic variant that renames the bound variable.' };
        return { ok: true, kind: 'step', done: E.isNormal(answer), msg: E.isNormal(answer) ? 'Correct. The expression is fully reduced.' : 'Correct. One lambda conversion done.' };
      }
    }
    if (capturing && E.alphaEqual(answer, current) && E.toStr(answer) !== E.toStr(current)) {
      // an alphabetic variant counts when it removes a capture
      const still = E.redexPaths(answer).filter((p) => E.betaCaptures(E.nodeAt(answer, p))).length;
      const before = redexes.filter((p) => E.betaCaptures(E.nodeAt(current, p))).length;
      if (still < before) return { ok: true, kind: 'variant', done: false, msg: 'Correct. An alphabetic variant; now the conversion captures no variable.' };
      return { ok: false, msg: 'That is an alphabetic variant, but the conversion would still capture a variable.' };
    }
    if (E.alphaEqual(answer, current)) return { ok: false, msg: 'That is the expression unchanged. Perform one lambda conversion.' };
    try {
      const nf = E.normalize(current);
      if (E.alphaEqual(answer, nf) || E.equivACη(answer, current)) return { ok: false, msg: 'That expression is equivalent, but it is more than one lambda conversion away. Perform one conversion at a time.' };
    } catch (e) {}
    return { ok: false, msg: 'That is not a lambda conversion of the current expression.' };
  }

  function containsProd(t) { if (isProd(t)) return true; if (isFun(t)) return containsProd(t.from) || containsProd(t.to); return false; }


  /* ---- Quantifier Raising tree utilities --------------------------------- */
  function findNodeById(root, id) {
    if (root.id === id) return root;
    for (const c of root.children || []) { const f = findNodeById(c, id); if (f) return f; }
    return null;
  }
  function findParentOf(root, childId) {
    for (const c of root.children || []) {
      if (c.id === childId) return root;
      const f = findParentOf(c, childId); if (f) return f;
    }
    return null;
  }
  // Clause-level labels a quantifier may raise to. Besides S/CP we include the
  // Chapter-12 functional projections (vP, AspP, PerfP, ModP, TenseP), so a
  // quantified subject/object can raise to the top of a tense/aspect tree.
  // S111: IP (C&C chapter 13) and t (the PTQ worksheets) are clauses too
  const CLAUSE_LABELS = ['S', 'IP', 'TP', 't', 'CP', 'vP', 'AspP', 'PerfP', 'ModP', 'TenseP'];
  function allSNodes(root) {
    // All clause nodes (actual clause nodes, not LP binder nodes)
    const out = [];
    (function walk(n) {
      const lbl = n.label || '';
      if ((CLAUSE_LABELS.includes(lbl) || (!lbl && n.children && n.children.length > 0 && !n.word)) && lbl !== 'LP')
        out.push(n);
      (n.children || []).forEach(walk);
    })(root);
    return out;
  }
  function isDominatedBy(root, ancestorId, nodeId) {
    const anc = findNodeById(root, ancestorId);
    if (!anc || anc.id === nodeId) return false;
    return !!findNodeById(anc, nodeId);
  }
  // S111: the index a raised quantifier carries. Predicate Abstraction binds
  // every variable of that index under the landing site, so it is the index of
  // a pronoun the phrase c-commands where it stands (the bound reading: every
  // dwarf trusts themselves₁), and otherwise one nothing in the tree uses. A
  // phrase that crosses a pronoun leaves it free (He₁ fears no evil creature).
  function raiseIndex(set, root, nodeId) {
    const used = new Set(), pronouns = [], path = [];
    let found = null;
    (function walk(n, up, binders) {
      const here = up.concat(n);
      if (n.id === nodeId) found = here;
      if (!n.children || !n.children.length) {
        const w = n.word || '', bare = indexOf(set, n), tr = traceOf(set, w);
        if (bare !== null) used.add(bare);
        else if (tr) used.add(String(tr.idx));
        else if (set && set.lex[w] && set.lex[w].term) for (const v of E.freeVars(set.lex[w].term)) {
          const m = v.match(/^x(\d+)$/);
          if (m) { used.add(m[1]); if (binders.indexOf(m[1]) === -1) pronouns.push({ idx: m[1], at: here }); }
        }
        return;
      }
      const idx = n.children.find((c) => indexOf(set, c) !== null);
      const inner = idx ? binders.concat(indexOf(set, idx)) : binders;
      n.children.forEach((c) => walk(c, here, inner));
    })(root, path, []);
    if (found) {
      let k = found.length - 2;                       // the first branching node over the phrase
      while (k >= 0 && found[k].children.length === 1) k--;
      const p = k >= 0 && pronouns.find((q) => q.at.indexOf(found[k]) !== -1 && q.at.indexOf(found[k + 1]) === -1);
      if (p) return parseInt(p.idx, 10);
    }
    let i = 1;
    while (used.has(String(i))) i++;
    return i;
  }
  function applyQR(root, dpId, targetSId, index) {
    const tree = JSON.parse(JSON.stringify(root));
    const dpParent = findParentOf(tree, dpId);
    if (!dpParent) throw new Error('DP has no parent');
    const dpIdx = dpParent.children.findIndex(c => c.id === dpId);
    const dp = dpParent.children[dpIdx];
    const trace = { id: 'qrt-' + index, word: 't_' + index, children: [] };
    dpParent.children[dpIdx] = trace;
    // find target (now with trace inside it)
    const targetInTree = findNodeById(tree, targetSId);
    const targetParent = findParentOf(tree, targetSId);
    const idxNode = { id: 'qridx-' + index, word: String(index), children: [] };
    const lpNode = { id: 'qrlp-' + index, label: 'LP', children: [idxNode, JSON.parse(JSON.stringify(targetInTree))] };
    const newS = { id: 'qrs-' + index, label: (targetInTree.label || 'S'), children: [dp, lpNode] };
    if (!targetParent) return newS;
    const tIdx = targetParent.children.findIndex(c => c.id === targetSId);
    targetParent.children[tIdx] = newS;
    return tree;
  }

  /* ---- LaTeX derivation export (S10/W15) --------------------------------- */
  // Emits a forest environment for a solved tree: every node shows its label,
  // denotation, type and (for inner nodes) the composition rule. `solution` is
  // a solveTree() result map. The requires-block travels with every export so
  // the snippet is self-documenting.
  const LATEX_PREAMBLE_NOTE = [
    '% ============================================================',
    '% COMPOSE derivation export — compose.tstephen.com',
    '% Requires in your document preamble:',
    '%   \\usepackage{forest}',
    '%   \\newcommand{\\cnode}[1]{{\\sffamily #1}}          % category label',
    '%   \\newcommand{\\crule}[1]{{\\tiny\\sffamily [#1]}}  % composition rule tag',
    '% ============================================================',
  ].join('\n');

  // Characters a tree label or a leaf word can carry that pdfLaTeX's text
  // mode lacks (S86: the aps sheets label nodes V′ and ΘP and have the leaf ∃).
  const LATEX_TEXT_UNICODE = { '′': "\\ensuremath{'}", '″': "\\ensuremath{''}", 'θ': '\\ensuremath{\\theta}', 'Θ': '\\ensuremath{\\Theta}',
    'λ': '\\ensuremath{\\lambda}', '∃': '\\ensuremath{\\exists}', '∀': '\\ensuremath{\\forall}', '¬': '\\ensuremath{\\neg}' };
  function latexTextEscape(str) {
    // ASCII specials first, then the Unicode, so no inserted command is re-escaped
    return String(str).replace(/[\\{}$&#^_%~]/g, (c) => ({ '\\': '\\textbackslash{}', '{': '\\{', '}': '\\}', '$': '\\$', '&': '\\&', '#': '\\#', '^': '\\^{}', '_': '\\_', '%': '\\%', '~': '\\~{}' }[c]))
      .replace(/[′″θΘλ∃∀¬]/g, (c) => LATEX_TEXT_UNICODE[c]);
  }

  function derivationToLaTeX(root, solution, opts) {
    const o = opts || {};
    function nodeTex(node, depth) {
      const pad = '  '.repeat(depth + 1);
      const m = solution[node.id];
      const parts = [];
      if (node.children && node.children.length) {
        parts.push('\\cnode{' + latexTextEscape(node.label || '·') + '}');
      } else {
        const ix = E.notation() === 'aps' && String(node.word || '').match(/^(.+)_([a-z]['’]?)$/);   // S159: every_x
        parts.push('\\textit{' + latexTextEscape(ix ? ix[1] : (node.word && plainLeaf(node.word)) || node.label || '') + '}' + (ix ? '$_{' + ix[2].replace('’', "'") + '}$' : ''));
      }
      if (m && m.term != null) {
        parts.push('{$' + E.toLaTeX(m.term) + '$}');
        const cat = E.notation() === 'aps' ? SL_CAT_SHORT[slKind(m)] : null;   // S159: the book has categories and no types
        if (cat) parts.push('{\\footnotesize\\itshape ' + cat + '}');
        else if (m.type != null) parts.push('{\\footnotesize $' + E.typeToLaTeX(m.type) + '$}');
        if (m.rule && m.rule !== 'lex' && m.rule !== 'trace') parts.push('\\crule{' + latexTextEscape(m.rule) + '}');
      }
      const cell = '{' + parts.join(' \\\\ ') + '}';
      if (!node.children || node.children.length === 0) return pad + '[' + cell + ']';
      return pad + '[' + cell + '\n' + node.children.map((c) => nodeTex(c, depth + 1)).join('\n') + '\n' + pad + ']';
    }
    const head = o.sentence ? '% "' + String(o.sentence).replace(/\n/g, ' ') + '"\n' : '';
    return LATEX_PREAMBLE_NOTE + '\n' + head +
      '\\begin{forest}\n' +
      '  for tree={align=center, l sep=26pt, s sep=22pt, inner sep=2pt}\n' +
      nodeTex(root, 0) + '\n' +
      '\\end{forest}\n';
  }

  // Universal module footer (W13f): mirror of engine.js.
  const LCFORMAT_API = { parseFile, parseJSON, parseDSL, rulesToConfig, parseTree, solveTree, applicable, candidateRules, inferType, expandList, refreshVars, SHIFTERS, applicableShifts, applyShift, findNodeById, findParentOf, allSNodes, isDominatedBy, applyQR, derivationToLaTeX,
    // the aps idiom (S86)
    candidateRulesFor, slLeaf, slOrders, slWhyNot, slWords, slIndexed, slCategory, slKind, SL_CAT_NAME, SL_CAT_SHORT, SL_RULES, raisableSL, raisedSL, toRaiseSL, landingSitesSL, applyQRSL, splitTarget, readTarget, meetsTarget, judgeAnswer, rootTypes, raiseIndex,
    // Lambda Calculator files (S91)
    isLC, parseIn, printIn, traceOf, treeIndexOf: indexOf, isVacuous, indexTypes, indexVar, plainLeaf, typedLeafIssues, leafMeaning, candidateFC, candidateEFA,
    readType, typeAlphaEqual, conversionStep, LBD_MESSAGE, compositionReach, waysOn,
    // one wording per rule (S154)
    RULE_SAYS, ruleSays, ruleLine, ruleText,
    // entries the student writes (S109)
    entryKey, studentEntryOf, readEntry, checkEntry, entryOutline, declaredVariables };
  if (typeof window !== 'undefined') window.LCFormat = LCFORMAT_API;
  if (typeof module !== 'undefined' && module.exports) module.exports = LCFORMAT_API;
})();
