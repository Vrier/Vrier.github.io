/* Recipe tables: the recipe behind a link.

     RecipePage.from(url)     a promise of { name, serves, time, ingredients, steps, source }, or of { error }
     RecipePage.read(html)    the recipe marked up in a page, or null: read() in fetch.py, step for step

   A page may not read other sites, so something else has to fetch the recipe. If this site's own
   reader is running (fetch.py, see install.sh) it is asked first; otherwise Jina Reader
   (https://jina.ai/reader/), a public service, is sent the link and nothing else. */
(function (root) {
  const listed = (x) => Array.isArray(x) ? x : x == null ? [] : [x];
  const box = document.createElement('textarea');
  const unescape = (s) => { box.innerHTML = s.replace(/</g, '&lt;'); return box.value; };
  const plain = (x) => unescape(unescape(typeof x === 'object' ? '' : String(x || ''))).replace(/<(?:br|\/p|\/li|\/div)\b[^>]*>/gi, '\n').replace(/<[^>]{0,500}>/g, '')
    .replace(/[^\S\n]+/g, ' ').replace(/\s*\n\s*/g, '\n').trim();
  const line = (x) => plain(x).replace(/\n/g, ' ');

  function recipesIn(x, depth = 0, out = []) {
    if (depth > 12 || !x || typeof x !== 'object') return out;
    if (!Array.isArray(x) && listed(x['@type']).some((t) => String(t).split('/').pop().toLowerCase() === 'recipe')) out.push(x);
    Object.values(x).forEach((y) => recipesIn(y, depth + 1, out));
    return out;
  }
  function stepsIn(x, section = '', depth = 0, out = []) {
    if (depth > 8 || !x) return out;
    if (typeof x === 'string') plain(x).split('\n').forEach((t) => { if (t) out.push({ section, text: t }); });
    else if (Array.isArray(x)) x.forEach((y) => stepsIn(y, section, depth + 1, out));
    else if (typeof x === 'object') {
      const inside = x.itemListElement || x.steps;
      if (inside && !x.text) stepsIn(inside, listed(x['@type']).includes('HowToSection') && plain(x.name) || section, depth + 1, out);
      else stepsIn(x.text || x.description || x.name, section, depth + 1, out);
    }
    return out;
  }
  function duration(iso) {
    const m = String(iso || '').trim().toUpperCase().match(/^P(?:(\d+)D)?(?:T(?:(\d+)H)?(?:(\d+)M)?(?:[\d.]+S)?)?$/);
    if (!m) return '';
    const all = (+m[1] || 0) * 1440 + (+m[2] || 0) * 60 + (+m[3] || 0), h = Math.floor(all / 60);
    return [h ? h + ' hr' : '', all % 60 ? all % 60 + ' min' : ''].filter(Boolean).join(' ');
  }
  function servings(x) {
    let best = listed(x).map(plain).reduce((a, b) => b.length > a.length ? b : a, '').replace(/(\d)\.0\b/g, '$1').slice(0, 60);
    const m = best.match(/^(\d+) (\d.*)$/); if (m) best = 'Serves ' + m[1] + ' (' + m[2] + ')';
    return /^\d+(?:\s?[-–]\s?\d+)?$/.test(best) ? 'Serves ' + best : best;
  }

  function read(html) {
    const doc = new DOMParser().parseFromString(html, 'text/html');      // inert: nothing in it runs or loads
    let best = { ingredients: [], steps: [] };
    doc.querySelectorAll('script[type*="ld+json"]').forEach((s) => {
      let data;
      try { data = JSON.parse(s.textContent.replace(/^\s*(?:<!--|\/\/<!\[CDATA\[)|(?:-->|\/\/\]\]>)\s*$/g, '').replace(/[\u0000-\u001f]+/g, ' ').trim().replace(/;+$/, '')); } catch (e) { return; }
      recipesIn(data).forEach((r) => {
        const got = { name: line(r.name || r.headline).replace(/\s+recipe$/i, '').slice(0, 120), serves: servings(r.recipeYield || r.yield), time: duration(r.totalTime) || duration(r.cookTime),
          ingredients: listed(r.recipeIngredient || r.ingredients).filter((i) => typeof i === 'string').map(line).filter(Boolean), steps: stepsIn(r.recipeInstructions) };
        const more = !!got.steps.length - !!best.steps.length || got.ingredients.length - best.ingredients.length;
        if (more > 0) best = got;
      });
    });
    if (!best.ingredients.length || !best.steps.length) {               // the older markup
      const texts = (names) => [...doc.querySelectorAll(names)].filter((e) => !e.parentElement.closest(names)).map((e) => { e.querySelectorAll('br,li,p').forEach((b) => b.before('\n')); return e.textContent.trim(); }).filter(Boolean);
      const flat = (t) => t.replace(/\s+/g, ' ');
      const ing = texts('[itemprop="recipeIngredient" i],[itemprop="ingredients" i]').map(flat), steps = texts('[itemprop="recipeInstructions" i]');
      if (ing.length && steps.length) best = { name: plain(doc.title.split(/ [|–—-] /)[0]).slice(0, 120), serves: '', time: '', ingredients: ing, steps: steps.length > 1 ? steps.map((t) => ({ section: '', text: flat(t) })) : stepsIn(steps[0]) };
    }
    if (!best.ingredients.length || !best.steps.length) return null;
    best.ingredients = best.ingredients.slice(0, 80).map((x) => x.slice(0, 300));
    best.steps = best.steps.slice(0, 80).map((s) => ({ section: s.section, text: s.text.slice(0, 3000) }));
    return best;
  }

  const own = (url) => fetch('api?url=' + encodeURIComponent(url)).then((r) => r.json());
  function jina(url) {
    const stop = new AbortController(), timer = setTimeout(() => stop.abort(), 45000);
    return fetch('https://r.jina.ai/', { method: 'POST', body: new URLSearchParams({ url, respondWith: 'html', engine: 'browser' }), credentials: 'omit', signal: stop.signal })
      .then((r) => r.text().then((t) => {
        if (r.status === 429) return { error: 'Too many at once. Try again in a minute.' };
        return read(t) || { error: /Just a moment|challenges\.cloudflare\.com|captcha-delivery|Access Denied/i.test(t.slice(0, 20000)) || r.status === 451 || r.status === 403 ? 'That site blocks this. Paste the recipe instead.' : r.ok ? 'No recipe found there. Paste it instead.' : 'That page did not load (' + r.status + '). Paste the recipe instead.' };
      }))
      .catch(() => ({ error: 'The page reader did not answer. Paste the recipe instead.' })).finally(() => clearTimeout(timer));
  }
  function from(text) {
    let u;
    try { u = new URL(/^[a-z][\w+.-]*:/i.test(text) ? text : 'https://' + text); } catch (e) { u = null; }
    if (!u || !/^https?:$/.test(u.protocol) || !u.hostname.includes('.') || u.username) return Promise.resolve({ error: 'That is not a link to a web page.' });
    u.hash = '';
    return own(u.href).catch(() => null).then((d) => d && !d.error ? d : jina(u.href)).then((d) => d.error ? d : Object.assign(d, { source: u.href }));
  }
  root.RecipePage = { from, read };
})(window);
