/* Copied unchanged from Vrier/compose compose/links.js at commit ecd5309 (COMPOSE v1.5.0),
   for the homepage demo (compose/demo.html). To refresh: copy the file again. */
/* ===========================================================================
   COMPOSE — what goes with what in a derivation (S114)

   The tree shows a formula at every node, and this file says how the parts of
   one belong to the parts of another, so that pointing at one can light the
   others. Three questions are answered:

     what binds a variable      the λ or the quantifier and the variables it
                                binds; for a variable that is free at a node,
                                the λ higher up that binds it
     where a phrase goes        a quantifier phrase, the index and the trace it
                                left when it was raised, and the part of every
                                formula above that came from it
     what a composition did     the slot of the function, the argument, and the
                                argument in the result
     what a target is made of   the target a finished derivation has reached,
                                each part with the word it came from (S157)
     where a word stands        a word of the lexicon, the leaves that hold it,
                                its part of the formulas above and its entry in
                                the Lexicon tab (S156)

   `model` runs the derivation again with each word's meaning marked with the
   id of its leaf (the mark `o` on a term's nodes, which the engine hands on
   through substitution). The formula a node shows can be the student's own
   wording of the same meaning, so the marked term is laid against it (`align`)
   and the shown term takes the marks. Where the two cannot be laid together
   the node's formula carries its own id throughout, and nothing is claimed
   about it.

   A link is { kind, say, boxes: [{ id, c }], marks: [{ id, part, c, … }] }: what
   it is in words (with two colours, `key` has the words that name each), the
   node boxes to ring and the tokens to light, c being 'a' or 'b'. A mark picks
   tokens by the leaf they came from (`under`, a node id, with what their
   quantifiers bind), by binder (`b` its number, `bn` its variable), by free
   variable (`v`), or takes the whole formula (`all`). E.toLinkedHTML
   writes what a token is on the token, and `paint` finds them there.

   Kept free of React so test/links.mjs can load it.
   =========================================================================== */
(function () {
  const E = window.LC, F = window.LCFormat;
  const isLeaf = (n) => !n.children || !n.children.length;
  const KIDS = ['fn', 'arg', 'dom', 'body', 'cond', 'e', 'l', 'r'];
  const isTerm = (x) => !!x && typeof x === 'object' && !!x.t;
  const mapKids = (t, f) => { const c = Object.assign({}, t); for (const k of KIDS) if (isTerm(c[k])) c[k] = f(c[k]); return c; };

  /* ---- marks --------------------------------------------------------------- */
  const mark = (t, id) => { const c = mapKids(t, (x) => mark(x, id)); c.o = id; return c; };
  // what a rule itself put in carries the id of the node it applied at; an
  // application rebuilt on the way takes the mark of its function
  const fill = (t, id) => { const c = mapKids(t, (x) => fill(x, id)); if (c.o === undefined) c.o = c.t === 'app' ? c.fn.o : id; return c; };

  /* ---- laying a marked term against the term shown -------------------------- */
  const AC = ['∧', '∨', '⊕', '⊓'], SWAP = ['=', '≠', '↔'];
  const flat = (t, op) => (t.t === 'bin' && t.op === op ? flat(t.l, op).concat(flat(t.r, op)) : [t]);
  const opsOf = (t, op) => (t.t === 'bin' && t.op === op ? opsOf(t.l, op).concat([t.o], opsOf(t.r, op)) : []);
  // t marked, s shown: s with the marks of t, or null. Bound variables may be
  // named differently and the members of a conjunction may come in any order.
  function align(t, s, to, from) {
    to = to || new Map(); from = from || new Map();
    if (!t || !s || t.t !== s.t) return null;
    const kids = (names) => {
      const c = Object.assign({}, s, { o: t.o });
      for (const k of names) { if (!t[k] && !s[k]) continue; const x = align(t[k], s[k], to, from); if (!x) return null; c[k] = x; }
      return c;
    };
    switch (t.t) {
      case 'sym': return (to.has(t.name) ? to.get(t.name) === s.name : t.name === s.name && !from.has(s.name)) ? Object.assign({}, s, { o: t.o }) : null;
      case 'lam': case 'quant': {
        if (t.q !== s.q || !t.dom !== !s.dom) return null;
        const to2 = new Map(to).set(t.v, s.v), from2 = new Map(from).set(s.v, t.v), old = from.get(s.v);
        if (old !== undefined && old !== t.v) to2.forEach((v, k) => { if (v === s.v && k !== t.v) to2.set(k, null); });
        const c = Object.assign({}, s, { o: t.o });
        for (const k of ['dom', 'body']) if (t[k]) { c[k] = align(t[k], s[k], to2, from2); if (!c[k]) return null; }
        return c;
      }
      case 'bin': {
        if (t.op !== s.op) return null;
        if (AC.indexOf(t.op) === -1) {
          const as = kids(['l', 'r']);
          if (as || SWAP.indexOf(t.op) === -1) return as;
          const l = align(t.r, s.l, to, from), r = l && align(t.l, s.r, to, from);
          return r ? Object.assign({}, s, { l, r, o: t.o }) : null;
        }
        const T = flat(t, t.op), S = flat(s, t.op), ops = opsOf(t, t.op);
        if (T.length !== S.length) return null;
        const got = [], used = T.map(() => false);
        const place = (i) => {
          if (i === S.length) return true;
          for (let j = 0; j < T.length; j++) {
            const at = (i + j) % T.length;                     // its own place first
            if (used[at]) continue;
            const x = align(T[at], S[i], to, from);
            if (!x) continue;
            used[at] = true; got[i] = x;
            if (place(i + 1)) return true;
            used[at] = false;
          }
          return false;
        };
        if (!place(0)) return null;
        let i = 0, k = 0;
        const build = (x) => { if (!(x.t === 'bin' && x.op === t.op)) return got[i++]; const l = build(x.l), o = ops[k++], r = build(x.r); return Object.assign({}, x, { l, r, o }); };
        return build(s);
      }
      default: return kids(KIDS);
    }
  }
  // λx.f(x) and f are one answer to the checker
  const eta = (t) => {
    const c = mapKids(t, eta);
    return c.t === 'lam' && !c.dom && c.body.t === 'app' && c.body.arg.t === 'sym' && c.body.arg.name === c.v && !E.freeVars(c.body.fn).has(c.v) ? c.body.fn : c;
  };
  const lay = (t, s) => align(t, s) || align(eta(t), s) || null;

  /* ---- the derivation, marked ----------------------------------------------- */
  const sub = (n) => String(n).replace(/\d/g, (d) => '₀₁₂₃₄₅₆₇₈₉'[d]);
  const nameOf = (v) => (v === 'w0' ? 'w' : sub(v));
  // a phrase in words: a trace is t₁, an index is nothing, and the variable the
  // book writes on a determiner (some_x) or a reflexive is left off
  function wordsOf(set, n) {
    if (!isLeaf(n)) return n.children.reduce((a, c) => a.concat(wordsOf(set, c)), []);
    const w = F.plainLeaf(n.word), t = w.match(/^t_?(\d+)$/i);
    if (!w || /^\d+$/.test(w)) return [];
    return [t ? 't' + sub(t[1]) : (set && set.idiom ? w.replace(/_[A-Za-z]['’]?$/, '') : w).replace(/_/g, ' ')];
  }
  // the index a daughter carries, and the index of a trace or an indexed pronoun
  const indexOf = (set, n) => (isLeaf(n) && n.word ? F.treeIndexOf(set, n) : null);
  const traceIx = (set, n) => { if (!isLeaf(n) || !n.word) return null; const t = F.traceOf(set, n.word); return t ? String(t.idx) : null; };

  function model(set, root, meaningOf) {
    const M = { set, root, at: {}, lost: 0 }, idxTypes = F.indexTypes(set, root);
    const idiom = !!(set && set.idiom);
    (function visit(node, parent) {
      const rec = M.at[node.id] = { id: node.id, node, parent: parent ? parent.id : null, leaf: isLeaf(node), parts: [], kids: [] };
      (node.children || []).forEach((c) => visit(c, node));
      const m = meaningOf(node);
      if (!idiom && !rec.leaf) {
        const idx = node.children.find((c) => indexOf(set, c) !== null);
        const real = node.children.filter((c) => indexOf(set, c) === null && !(F.isVacuous && F.isVacuous(set, c)));
        const lm = (node.label || '').match(/^λ(\d+)$/);
        if (idx && real.length === 1) rec.pa = { idx: String(indexOf(set, idx)), leaf: idx.id, child: real[0].id };
        else if (lm && node.children.length === 1) rec.pa = { idx: lm[1], leaf: null, child: node.children[0].id };
        if (rec.pa) rec.pa.v = F.indexVar(set, rec.pa.idx, idxTypes[rec.pa.idx]);   // the variable of the index (S147)
        rec.kids = real.map((c) => c.id);
      } else if (!rec.leaf) rec.kids = node.children.filter((c) => meaningOf(c)).map((c) => c.id);
      if (!m || !m.term) return;
      const base = m.shifted && m.baseMeaning ? m.baseMeaning : m;
      const show = (made, term) => { const got = made && lay(made, term); if (!got) M.lost++; return got || mark(term, node.id); };
      rec.type = m.type; rec.rule = base.rule;
      const top = (id) => { const p = M.at[id].parts; return p.length ? p[p.length - 1].term : null; };
      let made = null;
      if (rec.leaf) made = mark(base.term, node.id);
      else if (rec.pa) { const c = top(rec.pa.child); if (c) made = fill(E.normalize(E.Lam(rec.pa.v, c)), node.id); }
      else {
        const marked = (c) => { const r = M.at[c.id], t = r && top(c.id); return t ? Object.assign({}, meaningOf(c), { term: t, type: r.type }) : meaningOf(c); };
        const kids = rec.kids.map((id) => M.at[id].node);
        let rules = [];
        try { rules = idiom ? F.candidateRulesFor(set, node, marked) : F.candidateRules(kids.map(marked)); if (!idiom && base.rule === 'FC') rules.push(F.candidateFC(kids.map(marked))); if (!idiom && base.rule === 'EFA') rules.push(F.candidateEFA(kids.map(marked))); } catch (e) { rules = []; }
        const r = rules.find((x) => x.ok && x.abbr === base.rule);
        if (r) {
          made = fill(r.result.term, node.id); rec.name = r.name;
          const raw = r.raw || (r.result && r.result.raw);
          if (rec.kids.length === 2 && raw && raw.t === 'app') {
            const f = rec.kids.findIndex((id) => raw.fn === top(id));
            if (f > -1) { rec.fn = rec.kids[f]; rec.arg = rec.kids[1 - f]; }
          }
        }
      }
      const chain = m.shifted && m.baseMeaning ? (m.shiftChain && m.shiftChain.length ? m.shiftChain : [{ term: m.term, type: m.type, op: m.op }]) : [];
      rec.parts.push({ part: chain.length ? 'b' : 'm', term: show(made, base.term) });
      let type = base.type;
      chain.forEach((s, i) => {
        const op = F.SHIFTERS.find((x) => x.key === s.op), prev = rec.parts[rec.parts.length - 1].term;
        let t = null;
        try { t = op ? fill(F.applyShift(op, prev, type).term, node.id) : null; } catch (e) { t = null; }
        rec.parts.push({ part: 's' + i, term: show(t, s.term) });
        type = s.type;
      });
    })(root, null);
    return M;
  }

  // The marked term a node shows: part 'm' (its meaning), 'b' and 's0', 's1' …
  // (the meaning before a type shift, and each shift in turn).
  const termAt = (M, id, part) => { const r = M && M.at[id], p = r && r.parts.find((x) => x.part === part); return p ? p.term : null; };

  /* ---- walking the tree ------------------------------------------------------ */
  const up = (M, id) => { const out = []; let p = M.at[id] && M.at[id].parent; while (p) { out.push(p); p = M.at[p].parent; } return out; };
  const within = (M, id, top) => { let p = id; while (p) { if (p === top) return true; p = M.at[p] && M.at[p].parent; } return false; };
  const hasFree = (rec, v) => rec.parts.some((p) => E.freeVars(p.term).has(v));
  // is there anything in the term that came from under the node `top`?
  const holds = (M, t, top) => (t.o !== undefined && within(M, t.o, top)) || KIDS.some((k) => isTerm(t[k]) && holds(M, t[k], top));
  const lastPart = (r) => r.parts[r.parts.length - 1];
  const say = (M, id) => '“' + wordsOf(M.set, M.at[id].node).join(' ') + '”';
  // the nearest node over `id` that abstracts over the index i
  const binderOver = (M, id, i) => up(M, id).find((p) => M.at[p].pa && M.at[p].pa.idx === i) || null;

  // The variable v from the node `top` down: every formula it is free in, and
  // the words (traces, pronouns) it comes from. A node with no meaning yet is
  // passed through; one that has v bound ends the search below it.
  function freeUnder(M, top, v) {
    const out = { boxes: [], marks: [] };
    (function go(n) {
      const r = M.at[n.id], free = hasFree(r, v);
      if (r.parts.length && !free) return;
      if (free) { out.marks.push({ id: n.id, part: '*', v, c: 'a' }); if (r.leaf) out.boxes.push({ id: n.id, c: 'a' }); }
      (n.children || []).forEach(go);
    })(M.at[top].node);
    return out;
  }
  // The same for the node P that abstracts over an index: with the index, and
  // the λ it gives once P is composed.
  function boundBy(M, P) {
    const { idx, leaf, child, v } = M.at[P].pa, c = freeUnder(M, child, v), p = M.at[P].parts[0];
    c.words = c.boxes.length;
    if (leaf) c.boxes.unshift({ id: leaf, c: 'a' });
    const lam = p && p.term.t === 'lam';
    if (lam) c.marks.push({ id: P, part: p.part, b: 1, c: 'a' });
    return Object.assign(c, { v, slot: 'λ' + nameOf(lam ? p.term.v : v), idx });
  }

  /* ---- the links ------------------------------------------------------------- */
  const quantifies = (t) => !!t && t.to === 't' && !!t.from && t.from.from === 'e' && t.from.to === 't';
  // The node that abstracts over the index a raised phrase left: its sister.
  function raisedOver(M, id) {
    const r = M.at[id], p = r && r.parent && M.at[r.parent];
    if (!p || p.pa || p.kids.length !== 2 || p.kids.indexOf(id) === -1) return null;
    const P = p.kids.find((k) => k !== id);
    if (!M.at[P].pa) return null;
    return /^qrlp-/.test(P) || quantifies(r.type) || p.arg === P || p.fn === P ? P : null;
  }
  // In the book's trees (the aps idiom) the phrase carries its variable on the
  // determiner, [some_x bottle], and its sister holds the variable.
  function indexedOver(M, id) {
    const r = M.at[id], p = r && r.parent && M.at[r.parent];
    if (!(M.set && M.set.idiom) || !p || p.kids.length !== 2 || !r.parts.length) return null;
    const t = lastPart(r).term, sister = p.kids.find((k) => k !== id);
    return E.slIsPrefix(t) ? { v: t.arg.v, sister } : null;
  }
  // S159: an index of the book's trees and what it binds, from the tree alone, so
  // that it can be followed before anything is translated. A determiner's index
  // binds in the sister of its phrase and a relative pronoun's in its own sister.
  // EvExist binds inside the event phrase itself, and its ∃ is left out.
  const slOf = (M, id) => { const r = M.at[id]; return M.set && M.set.idiom && r && r.leaf ? F.slLeaf(r.node, M.set) : null; };
  const kidsOf = (M, id) => (M.at[id].node.children || []).map((c) => c.id);
  function binds(M, id) {
    const l = slOf(M, id), p = l && M.at[id].parent;
    if (!p || !l.index) return null;
    if (l.marker === 'rel') return { v: l.index, phrase: id, over: kidsOf(M, p).filter((k) => k !== id), at: p };
    if (l.rule !== 'lex' || (M.set.config && M.set.config.evex && l.word === '∃') || !M.at[p].parent) return null;
    return { v: l.index, phrase: p, over: kidsOf(M, M.at[p].parent).filter((k) => k !== p), at: M.at[p].parent };
  }
  const ownIndex = (M, id) => kidsOf(M, id).find((k) => { const b = binds(M, k); return b && b.phrase === id; }) || null;
  // the nearest index above that binds the copy or the pronoun `id`
  function indexOver(M, id, v) {
    for (let at = id; M.at[at].parent; at = M.at[at].parent) {
      for (const s of kidsOf(M, M.at[at].parent)) {
        if (s === at) continue;
        const d = binds(M, s) ? s : ownIndex(M, s), b = d && binds(M, d);
        if (b && b.v === v && b.over.indexOf(at) !== -1) return d;
      }
    }
    return null;
  }
  function indexLink(M, id) {
    const l = slOf(M, id); if (!l) return null;
    const v = l.rule === 'trace' ? l.term.name : null, d = v ? indexOver(M, id, v) : id, b = d && binds(M, d);
    if (v && !b) return { kind: 'binding', id, ix: v, boxes: [{ id, c: 'a' }], marks: [], say: v + ' is free: no index in this tree binds it.' };
    if (!b) return null;
    const boxes = [{ id: d, c: 'a' }], marks = [];
    if (b.phrase !== d) boxes.push({ id: b.phrase, c: 'a' });
    b.over.forEach((top) => {
      const c = freeUnder(M, top, b.v), mine = (x) => indexOver(M, x, b.v) === d;
      c.boxes.filter((x) => mine(x.id)).forEach((x) => boxes.push(x)); marks.push.apply(marks, c.marks.filter((x) => !M.at[x.id].leaf || mine(x.id)));
    });
    const n = boxes.length - (b.phrase !== d ? 2 : 1);
    // the quantifier or the λ it becomes, and the formula the quantifier stands in front of
    if (b.phrase !== d && M.at[b.phrase].parts.length) marks.push({ id: b.phrase, part: '*', b: 1, c: 'a' });
    if (M.at[b.at].parts.length) marks.push({ id: b.at, part: '*', bn: b.v, c: 'a' });
    return { kind: 'binding', id, ix: b.v, boxes, marks,
      say: say(M, b.phrase) + ' carries the index ' + b.v + (n ? ', which binds ' + b.v + ' in ' + b.over.map((k) => say(M, k)).join(' and ') + '.' : '. The node beside it holds no ' + b.v + ' to bind.') };
  }
  const phraseIndex = (M, id) => { const d = M.set && M.set.idiom ? ownIndex(M, id) : null; return d ? indexLink(M, d) : null; };
  // Where a phrase goes: its index and traces, and its part of what is above.
  function phraseLink(M, id) {
    const r = M.at[id]; if (!r) return null;
    const P = raisedOver(M, id), I = P ? null : indexedOver(M, id);
    if (!P && !I && !quantifies(r.type)) return null;
    const c = P ? boundBy(M, P) : I ? freeUnder(M, I.sister, I.v) : { boxes: [], marks: [] };
    const above = up(M, id).filter((a) => M.at[a].parts.some((p) => holds(M, p.term, id))).map((a) => ({ id: a, part: '*', under: id, c: 'a' }));
    if (!P && !c.boxes.length && !above.length) return null;
    if (I) { const d = ownIndex(M, id); if (d) c.boxes.unshift({ id: d, c: 'a' }); }
    const trace = P && c.boxes.some((b) => traceIx(M.set, M.at[b.id].node) === c.idx);
    const bit = P ? (trace ? ' left the trace t' + sub(c.idx) + ', which the index ' + c.idx + ' binds' : ' goes with the index ' + c.idx) : c.boxes.length ? ' binds ' + nameOf(I.v) : '';
    return { kind: 'phrase', id, boxes: [{ id, c: 'a' }].concat(c.boxes), marks: above.concat(c.marks),
      say: say(M, id) + bit + (above.length ? (bit ? '. Its' : ': its') + ' part of the formulas above is marked.' : '.') };
  }
  // What a composition did.
  function stepLink(M, id) {
    const r = M.at[id]; if (!r || r.leaf || !r.parts.length) return null;
    const last = (k) => lastPart(M.at[k]);
    if (r.pa) {
      const c = boundBy(M, id);
      return { kind: 'step', id, boxes: c.boxes, marks: c.marks, say: 'Predicate Abstraction: ' + c.slot + ' binds ' + nameOf(c.v) + ' in the formula below.' };
    }
    // S142: one daughter, whose meaning the node has
    if (r.kids.length === 1 && r.rule === 'NN' && M.at[r.kids[0]].parts.length) {
      const k = r.kids[0];
      return { kind: 'step', id, boxes: [{ id: k, c: 'a' }], marks: [{ id: k, part: last(k).part, all: true, c: 'a' }, { id, part: '*', under: k, c: 'a' }],
        say: 'Non-branching Node: the meaning of ' + say(M, k) + ' passes up unchanged.' };
    }
    if (r.kids.length !== 2 || !r.kids.every((k) => M.at[k].parts.length)) return null;
    const rule = r.name || r.rule;
    if (r.fn) {
      const f = last(r.fn), slot = f.term.t === 'lam' ? 'λ' + nameOf(f.term.v) : null;
      return { kind: 'step', id, boxes: [{ id: r.arg, c: 'a' }],
        marks: [{ id: r.arg, part: last(r.arg).part, all: true, c: 'a' }, { id, part: '*', under: r.arg, c: 'a' }].concat(slot ? [{ id: r.fn, part: f.part, b: 1, c: 'a' }] : []),
        say: rule + ': ' + say(M, r.arg) + (slot ? ' fills the slot ' + slot + ' of ' : ' is the argument of ') + say(M, r.fn) + '.' };
    }
    const cs = ['a', 'b'];
    return { kind: 'step', id, boxes: r.kids.map((k, i) => ({ id: k, c: cs[i] })),
      marks: r.kids.map((k, i) => ({ id: k, part: last(k).part, all: true, c: cs[i] })).concat(r.kids.map((k, i) => ({ id, part: '*', under: k, c: cs[i] }))),
      say: rule + ': a part from ' + say(M, r.kids[0]) + ' and a part from ' + say(M, r.kids[1]) + '.',
      key: r.kids.map((k, i) => ({ text: say(M, k), c: cs[i] })) };
  }
  // A word of the lexicon and where it stands in the tree (S156). A word is a
  // leaf that takes its meaning from the worksheet's lexicon: a trace, an
  // index, a word that means nothing and a leaf with an entry of its own in
  // the tree are none. `wordKey` is the word as the Lexicon tab compares it.
  const wordKey = (w) => String(w || '').toLowerCase();
  // S159: in the book's trees a determiner carries its index, every_x, and is the
  // word every; a copy of an index is no word
  const baseWord = (M, n) => { const x = F.slIndexed(M.set, n.word); return x ? x.word : n.word; };
  const isCopy = (M, n) => { const l = M.set && M.set.idiom ? F.slLeaf(n, M.set) : null; return !!l && l.sl === 'Variable'; };
  const isWord = (M, id) => {
    const r = M.at[id], n = r && r.node;
    if (n && r.leaf && isCopy(M, n)) return false;
    return !!n && r.leaf && !!n.word && n.entry == null && !F.traceOf(M.set, n.word) && indexOf(M.set, n) === null && !(F.isVacuous && F.isVacuous(M.set, n));
  };
  // the leaves that hold one of an entry's words, in the order of the tree
  function leavesOf(M, words) {
    const want = new Set((words || []).map(wordKey)), out = [];
    if (!M) return out;
    (function walk(n) { if (isWord(M, n.id) && want.has(wordKey(baseWord(M, n)))) out.push(n.id); (n.children || []).forEach(walk); })(M.root);
    return out;
  }
  // `from` is 'tree' for a leaf pointed at and 'lexicon' for an entry of the
  // Lexicon tab, which lights every place the word stands at.
  function wordLink(M, ids, from) {
    ids = (ids || []).filter((id) => M && isWord(M, id));
    if (!ids.length) return null;
    const marks = [], seen = {};
    let above = false;
    ids.forEach((id) => {
      if (M.at[id].parts.length) marks.push({ id, part: '*', all: true, c: 'a' });
      up(M, id).forEach((a) => {
        if (!M.at[a].parts.some((p) => holds(M, p.term, id))) return;
        above = true;
        if (!seen[a + ' ' + id]) { seen[a + ' ' + id] = 1; marks.push({ id: a, part: '*', under: id, c: 'a' }); }
      });
    });
    const n = ids.length, part = above ? ', and its part of the formulas above is marked.' : '.';
    return { kind: 'word', id: ids[0], ids, words: ids.map((id) => wordKey(baseWord(M, M.at[id].node))), boxes: ids.map((id) => ({ id, c: 'a' })), marks,
      say: say(M, ids[0]) + (from === 'lexicon' ? ' stands at ' + (n === 1 ? 'one place' : n + ' places') + ' in the tree' : ' takes its meaning from the lexicon') + part };
  }
  // The link of a node: where it goes for a phrase, a trace or an index, what
  // was done there for any other node. `step` asks for the second only.
  // a link reached from a word of the lexicon says which word, so that its entry lights too
  const named = (M, id, link) => { if (link && !link.words && M && isWord(M, id)) link.words = [wordKey(baseWord(M, M.at[id].node))]; return link; };
  const nodeLink = (M, id, step) => (step ? stepLink(M, id) : named(M, id, linkOf(M, id)));
  function linkOf(M, id) {
    const r = M && M.at[id]; if (!r) return null;
    if (r.leaf) {
      const own = r.parent && M.at[r.parent].pa && M.at[r.parent].pa.leaf === id ? r.parent : null;
      const t = r.parts.length && r.parts[0].term, i = own ? null : traceIx(M.set, r.node) || ((t && t.t === 'sym' && t.name.match(/^x(\d+)$/)) || [])[1];
      const P = own || (i ? binderOver(M, id, i) : null);
      if (P) {
        const g = M.at[P].parent, S = g && M.at[g].kids.find((k) => raisedOver(M, k) === P);
        if (S) return phraseLink(M, S);
        const c = boundBy(M, P);
        return { kind: 'binding', id, boxes: c.boxes, marks: c.marks, say: 'The index ' + c.idx + ' binds ' + nameOf(c.v) + '.' };
      }
    }
    if (r.leaf) { const own = indexLink(M, id); if (own) return own; }
    return phraseLink(M, id) || stepLink(M, id) || (r.leaf ? null : phraseIndex(M, id)) || wordLink(M, [id], 'tree');
  }
  // The link of a variable or a binder in a formula. `tok` is what the token
  // says of itself: { id, part, b, v, o, text, n }, text the binder as printed
  // and n how many variables it binds there.
  function varLink(M, tok) {
    const r = M && M.at[tok.id]; if (!r) return null;
    if (tok.b) {
      const q = !/^λ/.test(tok.text), marks = [{ id: tok.id, part: tok.part, b: tok.b, c: 'a' }];
      // the phrase a quantifier came from, or else its word
      const from = q && tok.o !== tok.id && M.at[tok.o] && M.at[tok.o].leaf && within(M, tok.o, tok.id) ? tok.o : null;
      const src = from && ([from].concat(up(M, from)).find((id) => id !== tok.id && within(M, id, tok.id) && (raisedOver(M, id) || indexedOver(M, id) || quantifies(M.at[id].type))) || from);
      return { kind: 'binding', id: tok.id, boxes: src ? [{ id: src, c: 'a' }] : [], marks,
        say: tok.text + ' binds ' + (tok.n ? (tok.n === 1 ? 'one occurrence' : tok.n + ' occurrences') + ' of ' + tok.text.replace(/^(λ|∀|∃|ι|[A-Za-z]+ )/, '') : 'nothing') + ' here' + (src ? ', and comes from ' + say(M, src) : '') + '.' };
    }
    const v = tok.v, ix = v && (v.match(/^[xwp](\d+)$/) || [])[1];
    if (!v || !hasFree(r, v)) return null;
    // a single letter is a variable of the book's trees and may be a constant elsewhere
    const typed = !!(M.set && M.set.idiom && M.set.typeEnv && M.set.typeEnv[v] !== undefined && (M.set.constEnv || {})[v] === undefined);
    if (!typed && v !== 'w0' && !/\d$/.test(v)) return null;
    const over1 = ix ? binderOver(M, tok.id, ix) : null, P = over1 && M.at[over1].pa.v === v ? over1 : null;
    if (P) { const c = boundBy(M, P); return { kind: 'binding', id: tok.id, boxes: c.boxes, marks: c.marks, say: nameOf(v) + ' is free here, and ' + (M.at[P].parts.length ? c.slot : 'the index ' + ix) + ' binds it higher up.' }; }
    // up to the last node it is free in, and the binder in the node over that
    let top = tok.id; for (const p of up(M, tok.id)) { const q = M.at[p]; if (q.parts.length && !hasFree(q, v)) break; top = p; }
    const over = M.at[top].parent, c = freeUnder(M, top, v);
    if (over && M.at[over].parts.length) c.marks.push({ id: over, part: M.at[over].parts[0].part, bn: v, c: 'a' });
    return { kind: 'binding', id: tok.id, boxes: c.boxes, marks: c.marks, say: nameOf(v) + (over && M.at[over].parts.length ? ' is free here, and is bound higher up.' : v === 'w0' ? ' is free: it is the world the sentence is evaluated in.' : ' is free: nothing in the tree binds it.') };
  }

  /* ---- on the page ------------------------------------------------------------ */
  // Drawn by setting data-lk on what is there already, so that lighting a link
  // never redraws a formula under the pointer.
  const clear = (el) => { if (el) el.querySelectorAll('[data-lk]').forEach((x) => x.removeAttribute('data-lk')); };
  // which tokens of one formula a mark picks; a token is { b, n, v, o }
  function lit(M, k, toks) {
    let bs = null;
    if (k.b) bs = [String(k.b)];
    if (k.bn) { const t = toks.find((x) => x.n === k.bn); bs = t ? [t.b] : []; }
    const from = (t) => !!k.under && t.o !== null && t.o !== undefined && within(M, t.o, k.under);
    if (k.under) bs = toks.filter((t) => t.n && from(t)).map((t) => t.b);
    return toks.map((t) => !!k.all || (!!k.v && t.v === k.v) || from(t) || (!!bs && !!t.b && bs.indexOf(t.b) !== -1));
  }
  function paint(el, M, link) {
    clear(el);
    if (!el || !link) return 0;
    let n = 0;
    const put = (x, c) => { if (!x.hasAttribute('data-lk')) { x.setAttribute('data-lk', c); n++; } };
    const boxes = {}; link.boxes.forEach((b) => { boxes[b.id] = b.c; });
    el.querySelectorAll('[data-lkbox]').forEach((x) => { const c = boxes[x.getAttribute('data-lkbox')]; if (c) put(x, c); });
    el.querySelectorAll('[data-fn]').forEach((x) => {
      const id = x.getAttribute('data-fn'), part = x.getAttribute('data-part');
      for (const k of link.marks) {
        if (k.id !== id || (k.part !== '*' && k.part !== part)) continue;
        const toks = Array.from(x.querySelectorAll('.lk'));
        lit(M, k, toks.map((t) => ({ b: t.getAttribute('data-b'), n: t.getAttribute('data-n'), v: t.getAttribute('data-v'), o: t.getAttribute('data-o') })))
          .forEach((yes, i) => { if (yes) put(toks[i], k.c); });
      }
    });
    return n;
  }
  // A target laid against the formula of the root (S157): the target's own term
  // with the marks of the derivation that reached it, so that each part says
  // which word it came from. Null where the root has no formula, where the two
  // cannot be laid together, and where the root's formula itself took no marks:
  // nothing is claimed then.
  function layOn(M, id, term) {
    const r = M && M.at[id];
    if (!r || !r.parts.length || !term) return null;
    const got = lay(lastPart(r).term, term);
    const fromBelow = (t) => (t.o !== undefined && t.o !== id) || KIDS.some((k) => isTerm(t[k]) && fromBelow(t[k]));
    return got && fromBelow(got) ? got : null;
  }
  // The entries of the Lexicon tab a link names (S156). A row says which words
  // it is the entry of in data-lexrow, a JSON list; `skip` is a row not to light,
  // the one pointed at.
  const rowWords = (x) => { try { return JSON.parse(x.getAttribute('data-lexrow')).map(wordKey); } catch (e) { return []; } };
  function paintWords(doc, link, skip) {
    if (!doc) return 0;
    let n = 0;
    doc.querySelectorAll('[data-lexrow]').forEach((x) => {
      const on = x !== skip && !!link && !!link.words && rowWords(x).some((w) => link.words.indexOf(w) !== -1);
      if (on) { x.setAttribute('data-lk', 'a'); n++; } else if (x.hasAttribute('data-lk')) x.removeAttribute('data-lk');
    });
    return n;
  }
  // the token of a formula at a point: the one under it, or for a finger the
  // nearest variable or binder within reach
  function tokenNear(formula, x, y, reach, which) {
    let best = null, d0 = reach;
    formula.querySelectorAll(which || '.lk[data-b], .lk[data-v]').forEach((t) => {
      for (const r of t.getClientRects()) {
        const d = Math.hypot(Math.max(r.left - x, 0, x - r.right), Math.max(r.top - y, 0, y - r.bottom));
        if (d < d0) { d0 = d; best = t; }
      }
    });
    return best;
  }
  // what a token says of itself, for varLink
  function readToken(t) {
    const f = t.closest('[data-fn]'), b = t.getAttribute('data-b'), scope = f || t.closest('.lx');
    const same = b ? Array.from(scope.querySelectorAll('.lk[data-b="' + b + '"]')) : [];
    return { id: f && f.getAttribute('data-fn'), part: f && f.getAttribute('data-part'), b: b ? Number(b) : 0, v: t.getAttribute('data-v'),
      o: same.length ? same[0].getAttribute('data-o') : t.getAttribute('data-o'), text: same.length ? same[0].textContent.replace(/[.:]\s*$/, '').trim() : '', n: Math.max(0, same.length - 1) };
  }

  const LINKS_API = { model, termAt, nodeLink, varLink, layOn, wordLink, leavesOf, isWord, wordKey, rowWords, paintWords, lit, paint, clear, tokenNear, readToken, align, mark, within };
  if (typeof window !== 'undefined') window.ComposeLinks = LINKS_API;
  if (typeof module !== 'undefined' && module.exports) module.exports = LINKS_API;
})();
