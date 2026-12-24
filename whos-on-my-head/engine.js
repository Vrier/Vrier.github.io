// The engine for Who's on my head?, a JavaScript version of the Python program. engine(players, questions) returns the functions the page uses.
(root => {
  const K = {"sort_rate": [0.01, 0.8931250000000002, 0.005, 0.025], "pair_weights": [-0.40757976861806616, 0.8220495299537561, -0.2573283129830346, 0.09310827046062195], "value": [1.6768580907449238, 1.1652416847616596, -1.9368061807660306, 0.00033011172312913395, 1.38659975927237, 0.16277776400491162, -1.012649548536545]};
  const [S0, S1, S2, WRONG] = K.sort_rate, REPEAT = 0.05, lg = Math.log2;
  const bytes = s => Uint8Array.from(atob(s), c => c.charCodeAt(0));
  const fold = s => s.toLowerCase().replace(/[øđłßı]/g, c => ({ø: "o", đ: "d", ł: "l", ß: "ss", ı: "i"})[c]).normalize("NFKD").replace(/\p{M}/gu, "").trim();

  root.engine = (players, questions) => {
    const N = players.length, M = questions.length, bits = questions.map(q => bytes(q.yes)), folded = players.map(p => fold(p.name));
    const has = (j, i) => bits[j][i >> 3] >> (7 - (i & 7)) & 1;
    // Most questions have a plain yes or no for every player; the fuzzy ones have their own chance of a yes for each player.
    // some: chances for a few players that replace the ones above, such as a second country or a club he never got a game for. [player, chance in 255ths, player, ...]
    const near = c => Math.min(1 - WRONG, Math.max(WRONG, c / 255)), YES = questions.map(q => q.chance ? Float64Array.from(bytes(q.chance), c => c ? near(c) : .5) : null), odd = questions.map(q => q.some ? new Map() : null);
    questions.forEach((q, j) => { for (let k = 0; q.some && k < q.some.length; k += 2) { odd[j].set(q.some[k], near(q.some[k + 1])); if (YES[j]) YES[j][q.some[k]] = near(q.some[k + 1]); } });
    const ans = (y, s) => [(1 - s) * y, (1 - s) * (1 - y), s];                  // yes, no, sort of
    const T = ans(1 - WRONG, S2), F = ans(WRONG, S2), ent = a => -a.reduce((t, x) => t + x * lg(x), 0), PLAIN = ent(T);
    const FZ = YES.map(Y => Y && (() => { const A = [0, 1, 2].map(() => new Float64Array(N)), noise = new Float64Array(N);
      Y.forEach((y, i) => { const a = ans(y, S0 + S1 * y * (1 - y)); a.forEach((x, k) => A[k][i] = x); noise[i] = ent(a); }); return {A, noise}; })());
    // the players a plain question isn't plain for: OD holds [player, yes, no, sort of, noise] by question, mine [question, yes, no, sort of, noise] by player
    const soft = y => Math.min(y, 1 - y) < WRONG + .002 ? S2 : S0 + S1 * y * (1 - y);        // a plain question answered plainly after all
    const mine = Array.from({length: N}, () => []), OD = odd.map((m, j) => m && !YES[j] ? [...m].map(([i, y]) => { const a = ans(y, soft(y)), h = ent(a); mine[i].push([j, ...a, h]); return [i, ...a, h]; }) : null);
    const isOdd = (j, i) => !!OD[j] && odd[j].has(i);
    const lists = Array.from({length: N}, () => []);                            // the plain questions with a yes, for each player
    bits.forEach((b, j) => { if (!YES[j]) b.forEach((v, c) => { if (v) for (let k = 0; k < 8; k++) if (v >> (7 - k) & 1 && c * 8 + k < N && !isOdd(j, c * 8 + k)) lists[c * 8 + k].push(j); }); });
    const gap = questions.map(q => q.chance ? bytes(q.chance) : null), unknown = (j, i) => !!gap[j] && gap[j][i] === 0 && !odd[j]?.has(i);            // a chance of 0 stands for no data
    const chance = (j, i) => YES[j] ? YES[j][i] : odd[j]?.get(i) ?? (has(j, i) ? 1 - WRONG : WRONG);
    const norm = p => { let t = 0; for (const x of p) t += x; return p.map(x => x / t); };

    function find(name) {
      const f = fold(name), w = f.split(/\s+/), last = w[w.length - 1]; if (!f) return -1;
      for (const ok of [n => n === f, n => n.split(/\s+/).includes(f) || n.endsWith(" " + f), n => n.includes(f), n => { const v = n.split(/\s+/); return v[v.length - 1] === last && n[0] === f[0]; }]) {
        let best = -1; folded.forEach((n, i) => { if (ok(n) && (best < 0 || players[i].fame > players[best].fame)) best = i; }); if (best >= 0) return best;
      }
      return -1;
    }
    function suggest(text, n = 6) {
      const f = fold(text); if (!f) return [];
      const rank = s => s.startsWith(f) || s.includes(" " + f) ? 0 : s.includes(f) ? 1 : 9;
      return folded.map((s, i) => [rank(s), -players[i].views, i]).filter(x => x[0] < 9).sort((a, b) => a[0] - b[0] || a[1] - b[1]).slice(0, n).map(x => x[2]);
    }
    function prior(card, used) {
      const s = players.map(p => p.score ?? -Infinity), w = K.pair_weights, c = players[card];
      if (c) { players.forEach((p, i) => s[i] += w[0] * Math.abs(p.fame - c.fame) + w[1] * (p.playing === c.playing) + w[2] * Math.abs(p.views - c.views) + w[3] * (p.band === c.band)); s[card] = -Infinity; }
      for (const i of new Set(used)) s[i] += Math.log(REPEAT);
      const m = Math.max(...s); return norm(Float64Array.from(s, x => Math.exp(x - m)));
    }
    const V = K.value, left = (H, t) => Math.max(1, V[0] + V[1] * H + V[2] * t + V[3] * H * H + V[4] * t * t + V[5] * H * t + V[6] * Math.sqrt(Math.max(H, 0)));

    // Everything worth doing now, best first: [questions needed in all, "ask" or "guess", which, chance of a yes]
    function options(p, asked, wide = 40, tiny = 1e-5) {
      let m = 0; for (const x of p) if (x > m) m = x;
      const ids = []; let z = 0; for (let i = 0; i < N; i++) if (p[i] > m * tiny) { ids.push(i); z += p[i]; }
      const n = ids.length, q = Float64Array.from(ids, i => p[i] / z), ql = q.map(x => x * lg(x)); let t = 0; for (let a = 1; a < n; a++) if (q[a] > q[t]) t = a;
      const pt = q[t]; if (n === 1 || pt > .999) return [[1, "guess", ids[t], pt]];
      let H = 0, r = 0; for (let a = 0; a < n; a++) if (a !== t) { const x = q[a] / (1 - pt); H -= x * lg(x); if (x > r) r = x; }
      const out = [[1 + (1 - pt) * left(H, r), "guess", ids[t], pt]];
      const y = new Float64Array(M), e = new Float64Array(M), o = new Float64Array(M), oe = new Float64Array(M), X = [0, 1, 2, 3].map(() => new Float64Array(M)), at = new Int32Array(N).fill(-1); let E = 0;
      for (let a = 0; a < n; a++) { E += ql[a]; for (const j of lists[ids[a]]) { y[j] += q[a]; e[j] += ql[a]; }
        at[ids[a]] = a; for (const x of mine[ids[a]]) { const j = x[0]; o[j] += q[a]; oe[j] += ql[a]; for (let k = 0; k < 4; k++) X[k][j] += q[a] * x[k + 1]; } }
      const P = [], gain = [];
      for (let j = 0; j < M; j++) {
        if (asked.has(j)) continue;
        let a, noise;
        if (FZ[j]) { const {A, noise: h} = FZ[j]; let u = 0, v = 0, w = 0; noise = 0; for (let b = 0; b < n; b++) { const i = ids[b]; u += A[0][i] * q[b]; v += A[1][i] * q[b]; w += A[2][i] * q[b]; noise += h[i] * q[b]; } a = [u, v, w]; }
        else { a = T.map((x, k) => x * y[j] + F[k] * (1 - y[j] - o[j]) + X[k][j]); noise = PLAIN * (1 - o[j]) + X[3][j]; }
        P[j] = a; const g = -a.reduce((s, x) => s + x * lg(Math.max(x, 1e-12)), 0) - noise; if (g > .005) gain.push([g, j]);
      }
      gain.sort((a, b) => b[0] - a[0]);
      for (const [, j] of gain.slice(0, wide)) {
        let cost = 1, hiT = 0, hiF = 0; if (!FZ[j]) for (let a = 0; a < n; a++) { if (q[a] <= hiT && q[a] <= hiF || isOdd(j, ids[a])) continue; if (has(j, ids[a])) { if (q[a] > hiT) hiT = q[a]; } else if (q[a] > hiF) hiF = q[a]; }
        for (let k = 0; k < 3; k++) {
          const z = P[j][k]; let s = 0, top = 0;
          if (FZ[j]) { const A = FZ[j].A[k]; for (let a = 0; a < n; a++) { const L = A[ids[a]] * q[a]; s += L * lg(L); if (L > top) top = L; } }
          else { s = T[k] * (e[j] + y[j] * lg(T[k])) + F[k] * (E - e[j] - oe[j] + (1 - y[j] - o[j]) * lg(F[k])); top = Math.max(T[k] * hiT, F[k] * hiF); if (o[j]) for (const x of OD[j]) { const a = at[x[0]]; if (a >= 0) { const L = x[k + 1] * q[a]; s += L * lg(L); if (L > top) top = L; } } }
          cost += z * left(lg(z) - s / z, top / z);
        }
        out.push([cost, "ask", j, P[j][0] + P[j][2] / 2]);
      }
      return out.sort((a, b) => a[0] - b[0]);
    }
    const weigh = (p, j, k) => { const w = p.map((x, i) => x * (FZ[j] ? FZ[j].A[k][i] : has(j, i) ? T[k] : F[k])); if (OD[j]) for (const x of OD[j]) w[x[0]] = p[x[0]] * x[k + 1]; return w; };
    // the questions that were written to be fun: left out unless asked for, and then taken whenever one is as good as the best, give or take SLACK
    const extra = new Set(questions.flatMap((q, j) => q.plain ? [j] : [])), SLACK = .1, light = o => o[1] === "guess" || !!questions[o[2]].fun;
    // options(), with the best few checked one question further
    function think(p, asked, fun = false, top = 6) {
      if (!fun && extra.size) asked = new Set([...asked, ...extra]);
      let out = options(p, asked); if (out.length < 2) return out;
      if (fun) { const good = out.filter(light); if (good.some(o => o[1] === "ask" && o[0] <= out[0][0] + SLACK)) out = good.concat(out.filter(o => !light(o))); top = Math.min(top, good.length || top); }
      const deep = out.slice(0, top).map(([c0, kind, k, y]) => {
        let c = 1;
        if (kind === "guess") { const q = p.slice(); q[k] = 0; c += (1 - y) * options(norm(q), asked, 20, 1e-4)[0][0]; }
        else for (let a = 0; a < 3; a++) { const q = weigh(p, k, a), z = q.reduce((s, x) => s + x, 0); c += z * (z > .02 ? options(norm(q), new Set([...asked, k]), 20, 1e-4)[0][0] : c0); }
        return [c, kind, k, y];
      });
      return deep.sort((a, b) => a[0] - b[0]).concat(out.slice(top));
    }
    function update(p, kind, k, a) {
      if (kind === "guess") { const q = p.slice(); q[k] = 0; return norm(q); }
      if (a === "?") return p;
      return norm(p.map((x, i) => { const y = chance(k, i), s = YES[k] ? S0 + S1 * y * (1 - y) : isOdd(k, i) ? soft(y) : S2; return x * ({y: (1 - s) * y, n: (1 - s) * (1 - y), s: s * y, t: s * (1 - y)})[a]; }));
    }
    // sharpen (T < 1) or flatten (T > 1) a set of probabilities, keeping only the players that pass a test
    const temper = (p, T, ok = () => true) => norm(p.map((x, i) => ok(i) ? x ** (1 / T) : 0));
    const draw = p => { let u = Math.random(), last = 0; for (let i = 0; i < N; i++) if (p[i] > 0) { last = i; if ((u -= p[i]) < 0) return i; } return last; };
    const entropy = p => { let H = 0; for (const x of p) if (x > 0) H -= x * lg(x); return H; };
    // the chance of a yes to every question, for someone who believes p
    const share = p => { const y = new Float64Array(M); for (let i = 0; i < N; i++) if (p[i] > 0) for (const j of lists[i]) y[j] += p[i]; YES.forEach((Y, j) => { if (Y) for (let i = 0; i < N; i++) y[j] += p[i] * Y[i]; else if (OD[j]) for (const [i, y_] of odd[j]) y[j] += p[i] * y_; }); return y; };
    const size = j => bits[j].reduce((t, v) => { for (; v; v &= v - 1) t++; return t; }, 0);               // how many players it is true of
    const used = players.flatMap((p, i) => p.used ? [i] : []);
    return {players, questions, find, suggest, prior, options, think, update, chance, entropy, temper, draw, used, size, share, unknown};
  };
})(typeof globalThis !== "undefined" ? globalThis : window);
