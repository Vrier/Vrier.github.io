/* Recipe tables: from a written recipe to a tree of steps, and from a tree to a table.

   A tree is { act, time, hot, parts }, a step applied to the ingredients { name, qty } and the
   earlier steps among its parts: the same shape as in recipes/build.py.

     RecipeTree.read(recipe)     { tree, missed } from { ingredients: [line], steps: [{ section, text }] }
     RecipeTree.paste(text)      such a recipe from pasted text
     RecipeTree.toText(tree)     the tree as an indented outline that can be edited, and
     RecipeTree.fromText(text)   back again
     RecipeTree.table(tree)      the HTML table, as build.py draws it

   There is no understanding here, only rules: a list of cooking verbs, the ingredients found by
   name, and what is in which pan. English recipes only. */
(function (root) {
  const set = (s) => new Set(s.split(/\s+/).filter(Boolean));

  /* ---- words ------------------------------------------------------------------------------ */
  const FRACTIONS = { '1/2': '½', '1/4': '¼', '3/4': '¾', '1/3': '⅓', '2/3': '⅔', '1/8': '⅛', '3/8': '⅜', '5/8': '⅝', '7/8': '⅞' };
  const NUM = '(?:\\d+(?:[.,]\\d+)?\\s?[½¼¾⅓⅔⅛⅜⅝⅞]?|[½¼¾⅓⅔⅛⅜⅝⅞])';
  const RANGE = NUM + '(?:\\s?(?:-|–|—|to|or)\\s?' + NUM + ')?';
  const tidy = (s) => String(s || '').replace(/\u2044/g, '/').replace(/[\u00a0\u2009\u202f]/g, ' ').replace(/[’‘]/g, "'").replace(/[“”]/g, '"')
    .replace(/(^|[^\d/])([1357]\/[2348])(?![\d/])/g, (m, a, f) => a + (FRACTIONS[f] || f)).replace(/(\d) ([½¼¾⅓⅔⅛⅜⅝⅞])/g, '$1$2').replace(/\s+/g, ' ').trim();
  const COUNT = { one: 1, two: 2, three: 3, four: 4, five: 5, six: 6, seven: 7, eight: 8, nine: 9, ten: 10, twelve: 12, fifteen: 15, twenty: 20, thirty: 30, forty: 40, 'forty-five': 45, sixty: 60, 'a couple of': 2, 'a few': '2–3', 'half an': '½', another: 1, an: 1, a: 1, 'half a': '½', 'a quarter': '¼' };
  const counted = (s) => s.replace(new RegExp('\\b(' + Object.keys(COUNT).sort((a, b) => b.length - a.length).join('|') + ')[ -](?=(?:more |further |heaped )?(?:(?:to|or) \\w+ )?(?:minutes?|mins?|hours?|seconds?|teaspoons?|tablespoons?|tsp|tbsp)\\b)', 'gi'), (m, w) => COUNT[w.toLowerCase()] + ' ');
  // two names for one thing, where one of them is two words
  const alias = (s) => s.replace(/\b(?:green|spring|salad) onion/gi, 'scallion').replace(/\bbell pepper/gi, 'capsicum').replace(/\b(red|green|yellow|orange) pepper(?!\w*corn|s? (?:flake|powder|paste|sauce|jelly))/gi, '$1 capsicum').replace(/\b(?:powdered|confectioners'?|icing) sugar/gi, 'icing sugar').replace(/\bheavy(?: whipping)? cream/gi, 'heavy cream');
  const NEAR = [[.125, '⅛'], [.25, '¼'], [1 / 3, '⅓'], [.375, '⅜'], [.5, '½'], [.625, '⅝'], [2 / 3, '⅔'], [.75, '¾'], [.875, '⅞']];
  const decimals = (s) => s.replace(/(?<![\d.,])(\d*)(\.\d+)(?!\d|\s?(?:g|kg|ml|l|oz|cm|inch|lit(?:er|re)s?|grams?|kilos?|ounces?)\b)/gi, (m, n, d) => { const f = NEAR.find((x) => Math.abs(x[0] - d) < .012); return f ? (+n || '') + f[1] : m; });
  const range = (s) => s.replace(/\s?(?:-|–|—|\bto\b|\bor\b)\s?/, '–').trim();

  const UNITS = [['tbsp', 'tablespoons?|tbsps?|tbs|tblsp|T'], ['tsp', 'teaspoons?|tsps?|t'], ['kg', 'kilograms?|kilos?|kgs?'], ['g', 'grams?|grammes?|gms?|g'],
    ['ml', 'millilit(?:er|re)s?|mls?'], ['litres', 'lit(?:er|re)s?|l'], ['fl oz', 'fluid ounces?|fl\\.? ?oz'], ['oz', 'ounces?|ozs?'], ['lb', 'pounds?|lbs?'],
    ['', 'cups?|cloves?|cans?|tins?|jars?|sticks?|pinch(?:es)?|dash(?:es)?|handfuls?|bunch(?:es)?|sprigs?|stalks?|slices?|pieces?|heads?|packets?|packages?|sachets?|knobs?|drizzle|splash|quarts?|pints?|leaves|sheets?|ribs?|blocks?|bags?|tubs?|glass(?:es)?|inch(?:es)?|cm']];
  const unitOf = (w) => { for (const [to, re] of UNITS) if (new RegExp('^(?:' + re + ')\\.?$', to === 'tbsp' || to === 'tsp' ? '' : 'i').test(w) || new RegExp('^(?:' + re + ')\\.?$').test(w.toLowerCase())) return to || w.toLowerCase().replace(/\.$/, ''); return null; };
  const ANYUNIT = UNITS.map((u) => u[1]).join('|');

  // words that describe an ingredient without naming it
  const PLAIN = set(`a an the of and or for with in to as from plus more extra your some any good quality few fresh freshly dried dry large small medium big thin thick fine finely coarse coarsely roughly
    chopped sliced diced minced grated shredded crushed peeled cubed halved quartered trimmed melted softened soft cold warm hot boiling lukewarm room temperature cooked uncooked raw ripe frozen thawed organic free range
    unsalted salted lightly toasted roasted beaten sifted packed heaping level whole ground boneless skinless lean extra-virgin virgin all-purpose purpose plain self-raising self-rising strong
    caster granulated golden light dark kosher sea table black white red green yellow brown baby young mixed assorted optional divided drained rinsed deseeded seeded pitted washed cut into pieces piece bite size sized inch thinly about approximately roughly each other
    favourite favorite homemade store bought low sodium fat reduced full natural pure active instant quick rolled flat smooth such like brand if needed taste serve serving garnish squeezed zested stemmed torn picked cored crumbled strips rounds rings chunks cubes wedges florets leaves leaf stalks stalk sprigs sprig cloves clove bunch handful pinch can cans tin tins jar tinned canned block stick sticks bulb head heads fillets fillet powder powdered seeds seed long short grain american european style temperature`);
  const SAME = { broth: 'stock', garbanzo: 'chickpea', cilantro: 'coriander', aubergine: 'eggplant', courgette: 'zucchini', prawn: 'shrimp', yoghurt: 'yogurt', confectioner: 'icing', chilli: 'chili', chile: 'chili' };
  // a kind, and the ingredients that a recipe may call by it
  const KINDS = {
    pasta: 'spaghetti penne linguine fettuccine rigatoni macaroni fusilli tagliatelle orzo lasagne lasagna orecchiette bucatini ziti farfalle noodle',
    cheese: 'parmesan cheddar mozzarella feta gruyere gruyère ricotta pecorino gouda halloumi paneer mascarpone',
    meat: 'beef pork lamb mince turkey chicken steak sausage', herb: 'basil parsley thyme oregano rosemary sage coriander mint dill chive tarragon bay',
    spice: 'cumin paprika turmeric coriander cinnamon cardamom cayenne chili nutmeg clove ginger allspice masala oregano pepper fennel caraway mustard salt',
    seasoning: 'salt pepper cumin paprika oregano garlic thyme cayenne', nut: 'almond walnut pecan cashew hazelnut pistachio peanut',
    vegetable: 'onion carrot celery pepper garlic courgette zucchini eggplant potato leek broccoli cauliflower mushroom squash cabbage tomato parsnip spinach kale', veg: 'onion carrot celery pepper garlic zucchini eggplant potato leek broccoli cauliflower mushroom squash cabbage tomato parsnip',
    liquid: 'water stock milk wine juice', chocolate: 'cocoa', noodle: 'ramen udon soba spaghetti', fish: 'salmon cod haddock tuna', bean: 'chickpea' };
  const DRY = set('flour sugar baking bicarbonate soda salt cocoa cinnamon ginger nutmeg cardamom clove allspice yeast oat cornstarch cornflour cornmeal polenta');
  const WET = set('egg milk oil vanilla yogurt buttermilk water honey syrup butter cream lemon juice');
  // what is in the kitchen anyway: naming it again rarely means the dish it went into
  const PANTRY = set('oil butter salt pepper water flour sugar ghee');
  const RESULTS = set('mixture mix sauce dough batter filling dressing marinade topping soup stew base crust glaze icing frosting syrup paste custard curry patty ball loaf cake cookie bun roll pie tart salad gravy pastry vinaigrette crumble content pesto puree marinade meatball dumpling');
  const VESSEL = 'bowl|jug|pan|saucepan|frying pan|frypan|pot|skillet|wok|casserole|processor|blender|mixer|tray|dish|tin|sheet|oven|cooker|griddle|kettle|dutch oven';
  const POT = /\b(pan|saucepan|frypan|pot|skillet|wok|casserole|dutch oven|cooker|griddle)\b/, BOWL = /\b(bowl|jug|processor|blender|mixer)\b/;

  const single = (w) => w.length < 4 ? w : /ies$/.test(w) && w.length > 5 ? w.slice(0, -3) + 'y' : /(tomato|potato|mango)es$/.test(w) ? w.slice(0, -2) : /(ch|sh|ss|x)es$/.test(w) ? w.slice(0, -2) : /leaves$/.test(w) ? 'leaf' : /[^s'u]s$/.test(w) ? w.slice(0, -1) : w;
  const norm = (w) => { const s = single(w.toLowerCase().replace(/'s$/, '')); return SAME[s] || s; };
  const words = (s) => (s.toLowerCase().match(/[a-zà-ÿ][a-zà-ÿ'-]*/g) || []);

  /* ---- ingredients ------------------------------------------------------------------------- */
  function ingredient(line) {
    let s = decimals(tidy(line).replace(/(\d)\.0+(?!\d)/g, '$1').replace(/^(\d+) ?- (?=\D)/, '$1 ').replace(/^([\d½¼¾⅓⅔⅛.\s–-]+) ?[cC]\. /, '$1 cups ').replace(/^(1|[½¼¾⅓⅔⅛]) +cups /, '$1 cup ')).replace(/^[^\wà-ÿ½¼¾⅓⅔⅛⅜⅝⅞(&]+/i, '').replace(/^optional:? /i, '').replace(/\(\s*[$£€][^)]*\)/g, '').replace(/\*+/g, '').trim();
    // "100g/3½oz": the metric one
    s = s.replace(new RegExp('^(' + RANGE + ')\\s?(g|kg|ml|l|litres?)\\s?/\\s?' + RANGE + '\\s?(?:fl\\s?oz|oz|lbs?|pints?|pt|in)(?:\\s' + RANGE + '\\s?(?:fl\\s?oz|oz))?\\b', 'i'), '$1$2');
    // "1/2 cup / 125 ml": the metric one again
    s = s.replace(new RegExp('^' + RANGE + '\\s?(?:' + ANYUNIT + ')\\s?/\\s?(' + RANGE + '\\s?(?:g|kg|ml|l)\\b)', 'i'), '$1').replace(/\b([a-z]{3,}) \1\b/gi, '$1');
    let qty = '', m;
    const optional = /\boptional\b/i.test(s), divided = /\bdivided\b|\bplus (?:more|extra)\b/i.test(s), toTaste = /\bto taste\b/i.test(s), maybe = /^[^\w]*optional\b/i.test(line);
    if ((m = s.match(new RegExp('^(?:about |approx\\.? |around )?(' + RANGE + ')(?:\\s?(?:x|×)\\s?(' + NUM + ')\\s?(g|ml|kg|oz)(?= )( (?:cans?|tins?|jars?|packs?|packets?|blocks?|bags?|boxes))?)?(?=$|[^\\d])', 'i')))) {
      const n = range(m[1]) + (m[2] ? ' × ' + m[2].trim() + ' ' + m[3] + (m[4] || '') : '');
      let rest = s.slice(m[0].length).trim(), size = '';
      const p = rest.match(new RegExp('^\\(?(' + RANGE + ')[\\s-]?(ounces?|oz|g|grams?|ml|lb|pound)\\.?\\)?\\s+(cans?|tins?|packages?|packets?|jars?|blocks?|bags?|boxe?s?|bottles?)\\b', 'i'));
      if (p) { size = ' (' + range(p[1]) + ' ' + unitOf(p[2]) + ')'; rest = rest.slice(p[0].length - p[3].length); }
      const w = rest.match(/^((?:fl\.? ?oz|fluid ounces?|[A-Za-z]+)\.?)(?=$|[\s,(/])/), u = w && unitOf(w[1]);
      const adj = !u && rest.match(new RegExp('^(heaped|heaping|level|scant|generous|large|small|big|good|rounded|packed) (' + ANYUNIT + ')\\b', 'i'));
      if (u) { qty = n + ' ' + u + size; rest = rest.slice(w[0].length); }
      else if (adj) { qty = n + ' ' + (/large|small|big|good/i.test(adj[1]) ? adj[1].toLowerCase() + ' ' : '') + unitOf(adj[2]); rest = rest.slice(adj[0].length); }
      else qty = n + size;
      s = rest.trim();
      if (/^(plus|\+) /i.test(s) && (m = s.match(new RegExp('^(?:plus|\\+) (' + RANGE + ') (' + ANYUNIT + ')\\b', 'i')))) { qty += ' + ' + range(m[1]) + ' ' + unitOf(m[2]); s = s.slice(m[0].length).trim(); }
    } else if ((m = s.match(/^an? ((?:small |large |big |good |generous )?(?:pinch|handful|dash|splash|drizzle|knob|bunch|few|couple|sprig|squeeze)(?: (?:of )?(?:sprigs?|leaves|drops))?)\b/i))) { qty = 'a ' + m[1].toLowerCase(); s = s.slice(m[0].length); }
    else if ((m = s.match(/^(pinch|handful|dash|splash|drizzle|knob)\b/i))) { qty = 'a ' + m[1].toLowerCase(); s = s.slice(m[0].length); }
    s = s.replace(/^\s*(?:\([^)]*\)\s*)*(?:of\s+)?/i, ''); if (qty) { s = s.replace(/^an? /i, ''); if (/^each /i.test(s)) { s = s.slice(5); qty += ' each'; } }
    s = s.replace(/\([^()]*\)/g, ' ').replace(/[()].*$/, '').replace(/\s+/g, ' ').replace(/ ,/g, ',').trim();
    let [head, ...rest] = s.split(/\s*[,;]\s*|\s+[-–—]\s+/);
    head = head.replace(/\b(?:to taste|optional|divided|as needed|(?:plus|and) (?:more|extra)\b.*|such as .*|at room temperature|for (?:the |deep |shallow )?(?:garnish|serving|dusting|greasing|frying|brushing|rolling|drizzling|decorat)\w*.*|to (?:serve|garnish|decorate|finish))\b.*$/i, '').trim();
    // "boneless, skinless chicken": the first word names nothing yet
    while (rest.length && words(head).every((w) => PLAIN.has(norm(w)) || PLAIN.has(w))) head += ' ' + rest.shift();
    // the first word or two of what follows, when it says how it is cut
    const cutUp = rest.map((r) => r.replace(/\b(?:and|or|then|into|plus|for|to|at|about|if)\b.*$/i, '').trim()).find((r) => /\b(?:chopped|sliced|diced|minced|grated|crushed|melted|softened|beaten|cubed|halved|quartered|shredded|crumbled|torn|soft|cold|drained|rinsed|mashed|sifted|toasted|peeled)$/i.test(r) && r.split(' ').length < 4 && !/packed/.test(r));
    if (!cutUp) head = head.replace(/^(.*[a-zà-ÿ]) ((?:finely |roughly |thinly |coarsely |lightly )?(?:chopped|sliced|diced|minced|grated|crushed|melted|softened|beaten|cubed|halved|quartered|shredded|crumbled|torn|sifted|toasted|peeled|crushed))$/i, (m, a, b) => /^(finely|roughly|thinly|coarsely|lightly|and|or|freshly)$|(?:ly|and|or)$/i.test(a) ? m : a + ', ' + b);
    let name = (head || s || tidy(line)).replace(/^[\s*•,.:–-]+|[\s,:.]+$/g, '');
    if (!/^[A-Z]{2}|^\w+[A-Z]|^[A-Z][\wà-ÿ']* [A-Z]/.test(name) && !/^(?:Parmesan|Greek|Dijon|Worcestershire|Italian|Thai|Cheddar|Gruy|Tabasco)/.test(name)) name = name.charAt(0).toLowerCase() + name.slice(1);
    const core = words(alias(head || s)).map(norm).filter((w) => w.length > 1);
    let named = core.filter((w) => !PLAIN.has(w));
    if (!named.length) named = core.filter((w) => !set('a an the of and or to').has(w)).slice(-1);
    // the noun it hangs on: the last one before "in", "with" or "or"
    const stem = words(alias(head || s).split(/\b(?:in|with|or|for|from)\b/i)[0]).map(norm).filter((w) => named.includes(w));
    return { name: cutUp ? name + ', ' + cutUp.toLowerCase() : name, qty: qty || (toTaste ? 'to taste' : optional || maybe ? 'optional' : ''), core, named, head: stem[stem.length - 1] || named[named.length - 1] || '', divided };
  }

  /* ---- verbs ------------------------------------------------------------------------------- */
  const HOT = set(`cook fry sauté saute simmer boil bake roast toast grill broil steam poach brown sear soften sweat melt heat warm reheat caramelise caramelize reduce braise blanch char scramble microwave deep-fry stir-fry pan-fry thicken wilt barbecue smoke parboil griddle scald`);
  const COLD = set(`mix whisk beat stir combine blend fold cream knead roll cut chop slice dice mince grate peel shape form press chill refrigerate freeze cool rest rise prove proof soak marinate drain rinse strain mash purée puree process pulse blitz toss
    rub sift crush crumble divide flip whip dissolve coat brush dip spread layer assemble fill stuff wrap season glaze decorate dust scoop shred trim halve quarter score pat thread skewer smash flatten dredge stand steep infuse whizz liquidise liquidize squeeze zest core deseed hull tear`);
  const ADD = set(`add dollop pour tip place put arrange spoon top sprinkle scatter drizzle garnish return transfer serve ladle lay crack break incorporate nestle squash dot finish drop throw plate squirt sit pile`);
  const PREP = set('chop slice dice mince grate peel trim cut shred halve quarter crush zest core deseed hull tear rinse drain pat soak score crumble squeeze toast');
  const ONTO = set('season sprinkle garnish top drizzle scatter brush dust decorate glaze dot finish');     // these add to what is there
  const SKIP = set(`preheat line grease set turn remove cover uncover let allow leave bring reserve store discard keep lower increase raise repeat check test make prepare start begin use wash gather position enjoy continue
    do try take lift open wipe save adjust taste switch have be get reheat move pull insert wait ensure see note lightly tuck run hold work measure weigh loosen invert unmould slide separate push carefully rotate butter flour oil scrape swirl tilt pop give`);
  const IDLE = set('stir mix toss combine flip');              // on their own, and with no time, not worth a box
  const VAGUE = set('cook heat warm fry');
  const LABEL = { saute: 'sauté', puree: 'purée', stand: 'stand', whizz: 'blitz', refrigerate: 'chill', serve: 'serve with', tip: 'add', put: 'add', place: 'add', pour: 'add', throw: 'add', drop: 'add', return: 'add', transfer: 'add', incorporate: 'add', nestle: 'add', dollop: 'spoon over', crack: 'add', break: 'add', sit: 'add', ladle: 'add', spoon: 'add', lay: 'add', top: 'top', finish: 'finish', plate: 'serve with' };

  /* ---- sentences and clauses ---------------------------------------------------------------- */
  const sentences = (t) => t.replace(/\bby (mix|combin|whisk|stirr|beat|blend|toss|sauté|melt|heat|simmer|cook|boil|fry)(?:t?ing|eing|ing)\b/gi, (m, v) => ', ' + ({ combin: 'combine', stirr: 'stir', beat: 'beat', sauté: 'sauté' }[v.toLowerCase()] || v)).replace(/\b(approx|min|mins|hr|hrs|tbsp|tsp|oz|lb|no|e\.g|i\.e|sec|secs)\./gi, '$1').split(/(?<=[.!?])\s+(?=[^a-z])|(?<=[a-zà-ÿ)][.!?])(?=[A-Z])|\s*[;\n]\s*/).map((s) => s.trim()).filter(Boolean);

  function clauses(sentence) {
    const toks = []; const re = /[A-Za-zà-ÿ][A-Za-zà-ÿ'-]*|[^\sA-Za-zà-ÿ]/g; let m;
    while ((m = re.exec(sentence))) toks.push({ w: m[0].toLowerCase(), at: m.index });
    const starts = [];
    let until = false, aside = false;
    for (let i = 0; i < toks.length; i++) {
      const { w } = toks[i], p = i ? toks[i - 1].w : '';
      if (/^[,:]$/.test(w)) { until = false; aside = false; }
      if (/^(until|till)$/.test(w)) until = true;
      if (/^(if|when|once|as|while|unless|before|after|which|that)$/.test(w)) aside = true;
      const known = HOT.has(w) || COLD.has(w) || ADD.has(w) || SKIP.has(w);
      if (!known) continue;
      let k = i - 1; while (k >= 0 && /ly$|^(again|just|now|immediately|either|first|next|finally|simply|also)$/.test(toks[k].w)) k--;
      const q = k < 0 ? '' : toks[k].w;
      let ok = k < 0 || /^[,:.)&–—-]$/.test(q) || /^(and|then|or)$/.test(q);
      if (!ok && /^(to|it|them)$/.test(p) && starts.length && /^(let|allow|leave|bring|continue|set|use)$/.test(starts[starts.length - 1].w) && !until) ok = true;
      if (!ok && starts.length && /^(let|allow|leave|continue)$/.test(starts[starts.length - 1].w) && i - starts[starts.length - 1].i < 6 && /^(cool|rest|stand|rise|prove|simmer|cook|soak|chill|marinate|sit|steep|infuse|boil|proof|bake)$/.test(w)) ok = true;
      // "In a small bowl whisk the eggs": no comma to go by
      if (!ok && !starts.length && !SKIP.has(w) && /^(in|into|to|on|over|using|with|at)$/.test(toks[0].w) && /^(bowl|jug|pan|saucepan|pot|skillet|wok|casserole|processor|blender|mixer|dish|oven|ingredients|mixture|heat|hand|hands|whisk|spoon|fork|knife|tin|tray|together|time)$/.test(p)) ok = true;
      if (!ok || aside && !/^[,]$/.test(q)) continue;
      if (until && SKIP.has(w)) continue;
      if (until && /^(brown|cool|set|thicken|crisp|soften|combine|melt|warm|reduce|top|smooth|wilt|rise)$/.test(w)) continue;
      if (k >= 0 && /^(oil|butter|flour|cream|core|salt|zest|dust|sheet|juice|top|dressing|line)$/.test(w) && !/^(the|it|them|each|a|an|with|over)$/.test((toks[i + 1] || {}).w || '') && !(q === ',' && !starts.length)) continue;
      if (/^(and|or|,)$/.test(q) && !(q === ',' && !starts.length) && /^(brown|cream|top|core|oil|butter|flour|salt|form|cool|warm|roll|rest|score|line|glaze|toast|zest|season|squash|dust|mince|sheet)$/.test(w) && !/^(the|it|them|a|an|to|for|until|with|in|on|each|over|out|into|all|by|slightly|completely|some)$/.test((toks[i + 1] || {}).w || '')) continue;
      starts.push({ w, i, at: toks[i].at }); until = false; aside = false;
    }
    return starts.map((s, n) => ({ verb: s.w, lead: n ? '' : sentence.slice(0, s.at), body: sentence.slice(s.at, n + 1 < starts.length ? starts[n + 1].at : undefined) }));
  }

  /* ---- times ------------------------------------------------------------------------------- */
  const celsius = (f) => Math.round((f - 32) / 1.8 / 5) * 5;
  function temperature(s) {
    const c = s.match(/(\d{2,3})\s?(?:°|º|degrees)?\s?C\b/) || s.match(/(\d{2,3})\s?(?:°|º|degrees)\s?(?:C|celsius|centigrade)\b/i);
    if (c) return c[1] + ' °C';
    const f = s.match(/(\d{3})\s?(?:°|º|degrees|deg)?\s?(?:F\b|fahrenheit)/i) || s.match(/(\d{3})\s?(?:°|º|degrees)/);
    return f ? celsius(+f[1]) + ' °C' : '';
  }
  const SPAN = '(' + RANGE + ')[\\s-]?(?:more |further |additional )?(seconds?|secs?|minutes?|mins?|hours?|hrs?|days?)\\b';
  const unitTime = (u) => /^s/i.test(u) ? 'sec' : /^m/i.test(u) ? 'min' : /^h/i.test(u) ? 'hr' : /s$/i.test(u) ? 'days' : 'day';
  function howLong(s) {
    const m = !/\bless than (?:the )?pack/i.test(s) && s.match(new RegExp(SPAN + '(?:(?:,| and)? ' + SPAN + ')?', 'i'));
    if (m) {
      const each = /\b(?:each|per|every|both|other|second) sides?|on each\b/i.test(s) ? ' a side' : '';
      return range(m[1]) + ' ' + unitTime(m[2]) + (m[3] && unitTime(m[2]) === 'hr' && unitTime(m[4]) === 'min' ? ' ' + range(m[3]) + ' min' : '') + each;
    }
    if (/\bovernight\b/i.test(s)) return 'overnight';
    if (/\b(?:pack(?:age|et)?|box)(?:'s)? (?:instructions|directions)/i.test(s)) return 'see packet';
    const u = s.match(/\b(?:until|till)\s+([^,.;:()]+)/i);
    if (!u) return '';
    let t = u[1].replace(/\b(?:about|and|or|then|but|with|when|to|in|on|at|by)\b.*$/i, '').replace(/^(?:it's|it is|they're|they are|the [\w ]+? (?:is|are|has|have)|just|all|very)\s+/i, '').replace(/\b(?:just|nicely|completely|fully|well|very|lightly|all the way)\s+/gi, '').trim();
    return t && t.split(' ').length <= 3 && !/^(the|you|it|they|a|an|ready|needed|use|serving|required|combined|incorporated|well|mixed)\b|(?:combined|incorporated|blended|mixed)$/i.test(t) ? 'until ' + t.toLowerCase() : '';
  }

  /* ---- a written recipe, read -------------------------------------------------------------- */
  function read(recipe) {
    const ings = recipe.ingredients.map((l) => l.trim()).filter((l) => l && !/:$/.test(l)).map(ingredient).filter((g) => g.name);
    ings.forEach((g) => { g.uses = []; });
    const open = [];                       // what is under way: { node, vessel, name, fresh }
    let cur = null, oven = '', section = '', force = false;
    // what the dish is called is what it becomes: "spread the hummus"
    const dish = new Set(words(String(recipe.name || '').split(/\b(?:with|and|in|on|for)\b|[(,|–-]/i)[0]).map(norm).slice(-1).filter((w) => w !== 'recipe' && !ings.some((g) => g.named.includes(w))));
    const leaf = (g, qty) => { const l = { g, name: g.name, qty: qty || g.qty, told: !!qty }; g.uses.push(l); return l; };
    const holds = (n, g) => n.g ? n.g === g : n.parts.some((p) => holds(p, g));
    const compOf = (g) => open.find((c) => holds(c.node, g));
    const step = (act, time, hot, parts, more) => Object.assign({ act, time, hot, parts }, more);
    const close = (c) => { const k = open.indexOf(c); if (k >= 0) open.splice(k, 1); };
    const start = (node, more) => { const c = Object.assign({ node, vessel: '', name: section, prep: false }, more); open.push(c); return c; };

    // Which ingredients a stretch of text names.
    function mentions(text) {
      const toks = []; const re = /[A-Za-zà-ÿ][A-Za-zà-ÿ'-]*/g; let m;
      while ((m = re.exec(text))) toks.push({ w: norm(m[0]), raw: m[0].toLowerCase(), at: m.index, end: m.index + m[0].length });
      const out = [], taken = new Set(), unused = () => ings.filter((g) => !g.uses.length);
      const all = text.match(/\b(?:all|remaining|rest|other)\b(?: of)?(?: the)?(?: other| remaining| rest)?(?: [\w-]+)? ingredients\b/i), kind = text.match(/\b(dry|wet) (?:ingredients|mix)/i);
      if (kind) { const pool = kind[1].toLowerCase() === 'dry' ? DRY : WET; const hit = ings.filter((g) => g.core.some((w) => pool.has(w)));
        const made = open.find((c) => hit.filter((g) => holds(c.node, g)).length > 1);   // mixed already: that, and nothing new
        (made ? hit.filter((g) => holds(made.node, g)).slice(0, 1) : hit.some((g) => !g.uses.length) ? hit.filter((g) => !g.uses.length) : hit.slice(0, 1)).forEach((g) => out.push({ g, at: kind.index, many: true })); }
      else if (all && !/except|apart/i.test(text)) {
        let pool = unused();      // "all the cake ingredients": up to where the list starts over
        if (/\ball (?:of )?the (?!other|remaining|rest)[\w-]+ ingredients/i.test(all[0])) { const again = pool.findIndex((g, i) => pool.slice(0, i).some((h) => h.head === g.head)); if (again > 2) pool = pool.slice(0, again); }
        pool.forEach((g) => out.push({ g, at: all.index, many: true }));
      }
      const cands = [];
      toks.forEach((t, i) => {
        if (t.raw === 'peppers' && !ings.some((g) => g.head === 'pepper' && /peppers/i.test(g.name))) t.w = 'capsicum';
        if (/^(oven|bowl|pan|side|stick|clove|head|top|heat|minute|water-bath)$/.test(t.w)) return;
        ings.forEach((g) => {
          if (!g.named.includes(t.w)) return;
          const isHead = t.w === g.head; let score = isHead ? 3 : 1, from = i, to = i;
          while (from > 0 && g.core.includes(toks[from - 1].w) && text.slice(toks[from - 1].end, toks[from].at).trim() === '') { from--; score += g.named.includes(toks[from].w) ? 2 : 1.5; }
          while (to + 1 < toks.length && g.core.includes(toks[to + 1].w) && text.slice(toks[to].end, toks[to + 1].at).trim() === '') { to++; score += g.named.includes(toks[to].w) ? 2 : 1.5; }
          if (!isHead && from === to && ings.some((h) => h !== g && h.head === t.w)) return;
          cands.push({ g, from, to, score, i });
        });
        if (KINDS[t.w] && !ings.some((g) => g.head === t.w)) {
          const inKind = set(KINDS[t.w]), hit = ings.filter((g) => g.named.some((w) => inKind.has(w)));
          const pick = hit.filter((g) => !g.uses.length);
          (/s$/.test(t.raw) || /^(veg|meat|pasta|cheese|seasoning|liquid)$/.test(t.w) ? (pick.length ? pick : hit.slice(0, 1)) : (pick.length ? pick : hit).slice(0, 1)).forEach((g) => cands.push({ g, from: i, to: i, score: .5, i, many: true }));
        }
      });
      cands.sort((a, b) => b.score - a.score || a.from - b.from);
      const best = {};
      cands.forEach((c) => {
        const key = c.i, lead = best[key];
        for (let k = c.from; k <= c.to; k++) if (taken.has(k) && !(lead && lead.score === c.score && lead.from === c.from)) return;
        if (lead) { // two that fit equally well: both when they are kinds of one thing ("the beans"), else the one not used yet
          const plural = toks[c.i].raw !== toks[c.i].w;
          if (c.many || (plural && c.g.named.join() !== lead.g.named.join() && !lead.g.uses.length === !c.g.uses.length)) out.push({ g: c.g, at: toks[c.from].at, end: toks[c.to].end });
          else if (lead.g.uses.length && !c.g.uses.length && !lead.swapped) { const o = out.find((x) => x.g === lead.g && x.at === toks[lead.from].at); if (o) { o.g = c.g; best[key] = Object.assign({}, c, { swapped: true }); } }
          return;
        }
        best[key] = c; for (let k = c.from; k <= c.to; k++) taken.add(k);
        out.push({ g: c.g, at: toks[c.from].at, end: toks[c.to].end });
      });
      const seen = new Set();
      return { found: out.sort((a, b) => a.at - b.at).filter((o) => !seen.has(o.g) && seen.add(o.g)), toks, taken };
    }

    function clause(c, first, whole) {
      let { verb, lead, body } = c;
      const text = lead + body;
      if (/\boven\b(?!-)|\bgrill\b|\bbroiler\b/i.test(body) && /preheat|heat|turn|set|increase|reduce|raise|lower/i.test(text)) { const t = temperature(text); if (t) oven = t; if (!/bake|roast|cook/.test(verb)) return; }
      // let it rest, bring to the boil, set aside for an hour
      if (/^(let|allow|leave)$/.test(verb)) { if (!howLong(body)) return; verb = /\bcool/.test(body) ? 'cool' : /\b(rise|prove|proof|double)/.test(body) ? 'rise' : 'rest'; }
      else if (/^(set|transfer|remove)$/.test(verb) && /\baside\b|\bto an? (?:\w+ )?(?:plate|platter|bowl)\b/.test(body)) { if (!howLong(body)) { if (cur && !cur.node.weak && !mentions(body).found.some((f) => !f.g.uses.length)) force = force || 'aside'; return; } verb = /\bcool/.test(body) ? 'cool' : 'rest'; }
      else if (/^(put|place|transfer|return)$/.test(verb) && /\b(fridge|refrigerator|freezer)\b/.test(body)) verb = /freezer/.test(body) ? 'freeze' : 'chill';
      else if (/^(put|place|transfer|return|cover|uncover|slide|pop|set)$/.test(verb) && /\boven\b/.test(body) && howLong(body)) verb = 'bake';
      let boil = '';
      if ((/^(bring|return|raise|increase|heat)$/.test(verb)) && /\b(?:boil|simmer|bubble)\b/.test(body)) { boil = /simmer/.test(body) ? 'simmer' : 'boil'; verb = boil; }
      if (/^(reduce|lower|turn)$/.test(verb) && /\b(heat|flame|temperature|speed|oven)\b/.test(body)) { if (/\bsimmer\b/.test(body)) verb = 'simmer'; else if (/\bcook\b/.test(body)) verb = 'cook'; else return; }
      if (/\bpot|pan\b/.test(body) && /\b(?:pot|pan|saucepan) of (?:\w+ ){0,3}water\b/.test(text) && !mentions(body.replace(/water/g, '')).found.length) { force = true; return; }
      if (verb === 'serve' && /\b(hot|warm|immediately|straight|at once|cold|chilled)\b/.test(body) && !/\bwith\b/.test(body)) return;
      // "meanwhile, make the filling": what comes next is a start of its own
      const makes = /^(make|prepare|start)$/.test(verb) && body.match(/^\w+ (?:on |with )?(?:the|your|a) (?:[\w-]+ )?([a-z]+)\b/i);
      if (makes && RESULTS.has(norm(makes[1])) && !(cur && cur.node.weak)) { force = !!cur; section = makes[1].toLowerCase(); return; }
      if (/\bfor (?:longer|later|up to)\b|\bstorage\b/i.test(body) && /^(freeze|chill|refrigerate|rest)$/.test(verb)) return;
      if (SKIP.has(verb) || /\bone (?:last|final|more) time\b/.test(body) && !howLong(body)) {
        // nothing to draw, but "it" in what follows is what this names: "whisk the egg mixture again and pour it over"
        if (/\b(?:mixture|sauce|dressing|batter|marinade|custard|glaze)\b/i.test(body)) { const f = mentions(body).found.find((x) => x.g.uses.length), k = f && compOf(f.g); if (k) cur = k; }
        return;
      }
      if (verb === 'heat' && /\b(?:grill|griddle|barbecue|oven|broiler)\b/.test(body)) return;

      // what the clause names: not what it only describes ("until the onions are soft", "leaving the rest")
      const hide = (s) => s.replace(/\b(?:until|till|so that|so|reserving|leaving|except|without|to prevent|to avoid|making sure|be careful|as you|instead of|if using|if you)\b[^,.;]*(?=[,.;]|$)/gi, (m) => /if using/i.test(m) ? m : ' '.repeat(m.length));
      const seenText = hide(lead).replace(/\b(?:when|once|while|after|as soon as)\b[^,]*/gi, (m) => ' '.repeat(m.length)).replace(/\bfor the [^:,]*[:,]/i, (m) => ' '.repeat(m.length)) + hide(body);
      const { found, toks, taken } = mentions(seenText);
      const news = [], refs = new Set();
      const kindOnly = /\b(?:dry|wet) (?:ingredients|mix)/i;
      found.forEach((f) => {
        const before = seenText.slice(Math.max(0, f.at - 40), f.at), after = seenText.slice(f.end || f.at, (f.end || f.at) + 22);
        const mixture = /^\s*(?:(?:and \w+ )?(?:mixture|mix)|sauce|dough|batter|paste|filling)\b/i.test(after);
        const q = before.match(new RegExp('(' + RANGE + '\\s?(?:' + ANYUNIT + ')?)\\s+(?:of )?(?:the )?(?:\\w+ )?$', 'i')) || before.match(/\b(half|a third|a quarter|most|a little|some|a pinch|a handful|a splash|a drizzle)(?: of)?(?: the| your)?\s+(?:\w+ )?$/i);
        const rest = /\b(?:remaining|rest of(?: the)?|reserved|other half of(?: the)?|leftover)\s+(?:\w+ )?$/i.test(before);
        let part = q ? q[1].trim() : '';
        if (part && !/[a-z]/i.test(part)) part = '';
        const u = part.match(new RegExp('^(' + RANGE + ')\\s?(' + ANYUNIT + ')$', 'i')); if (u) part = range(u[1]) + ' ' + unitOf(u[2]);
        if (!f.g.uses.length) { if (mixture && open.length) return; news.push(leaf(f.g, part)); }
        else if (!mixture && (rest || part && !/^(some|a little|most)$/i.test(part)) && (f.g.divided || f.g.uses[0].told)) news.push(leaf(f.g, rest ? 'the rest' : part));
        else if (mixture || f.many && kindOnly.test(seenText) || !PANTRY.has(f.g.head) || /\b(?:in|to|into|with|over|around) (?:the|this|that) (?:\w+ )?$/i.test(before)) { const k = compOf(f.g); if (k) refs.add(k); }
      });
      // what the clause calls by what it has become: "the sauce", "the dough"
      let pronoun = /\b(it|them|these|everything|this)\b/i.test(body);
      toks.forEach((t, i) => {
        if (taken.has(i) || !(RESULTS.has(t.w) || dish.has(t.w)) || t.at < lead.length && /when|once/i.test(lead) || seenText[t.at] === ' ') return;
        const named = open.find((o) => o !== cur && o.name && words(o.name).map(norm).includes(t.w)) || open.find((o) => o.name && words(o.name).map(norm).includes(t.w));
        if (named) refs.add(named);
        else if (/^(mixture|content)$/.test(t.w) || !refs.size) pronoun = true;
        else { const other = open.filter((o) => !refs.has(o) && !o.prep).pop(); if (other) refs.add(other); }
      });
      const fresh = new RegExp('\\b(?:in|into|using|with|to) (?:an?|another) (?:[\\w-]+,? ){0,5}(?:' + VESSEL + ')\\b|\\bseparate(?:ly)?\\b|\\bmeanwhile\\b|\\bin the meantime\\b', 'i').test(text);
      const same = /\b(?:same|to the|in the|into the|over the) (?:[\w-]+ )?(?:pan|pot|skillet|bowl|saucepan|wok|casserole|processor|blender)\b/i.test(text);
      const into = text.match(/\b(?:to|into|in|over) the (?:[\w-]+ )?(\w+)\b/i);
      if (same && into && !fresh) { const want = POT.test(into[1]) ? 'pot' : BOWL.test(into[1]) ? 'bowl' : ''; const k = want && open.filter((o) => o.vessel === want).pop(); if (k && k !== cur && cur && cur.vessel !== want) refs.add(k); }

      const hot = HOT.has(verb), adds = ADD.has(verb) || ONTO.has(verb) || /^(?:gently |slowly |gradually )?\w+ (?:in|through|into)\b(?! half| thirds| a | batches)/i.test(body) && /^(stir|fold|beat|whisk|mix|blend|rub|knead|toss|work|cut)$/.test(verb);
      let time = howLong(body), act = LABEL[verb] || verb;
      if (/^(?:stir|fold|beat|whisk|mix|rub|cut)$/.test(verb) && adds && (news.length || refs.size)) act = verb + ' in';
      if (hot) {
        if (/\buncover(?:ed)?\b|\blid off\b/i.test(whole)) act += ', lid off'; else if (/\bcover(?:ed)?\b(?! with water)|\blid on\b|\bwith (?:a|the) lid\b/i.test(whole) && /^(simmer|cook|steam|boil|sweat|poach|braise)/.test(act)) act += ', lid on';
        const t = temperature(body) || (/^(bake|roast)/.test(act) ? oven : ''); if (t && /^(bake|roast|grill|broil)/.test(act)) time = t + (time ? ', ' + time : '');
      }
      const vessel = POT.test(text) || hot && !/bake|roast/.test(verb) ? 'pot' : BOWL.test(text) ? 'bowl' : '';
      const plainAdd = ADD.has(verb) && act === 'add';

      // preparing one thing on its own: it waits until it is called for
      if (PREP.has(verb) && news.length && !refs.size && !/\b(?:into|over|onto|to) (?:the|each)\b/i.test(body) && !adds) { (verb === 'soak' ? [news] : news.map((n) => [n])).forEach((ns) => {
        // "grate the ginger", where the list has it grated already
        const done = new RegExp('\\b' + verb.replace(/e$/, '') + '\\w?ed\\b', 'i').test(ns[0].name);
        start(done ? ns[0] : step(act, time, hot, ns), { prep: true, vessel: 'prep' }); }); return; }

      if (!news.length && !refs.size) { if (force === 'aside') force = false; if (cur) alone(cur, act, time, hot, verb, first, plainAdd); return; }
      if (!news.length && refs.size === 1 && ![...refs].some((r) => r !== cur && r.prep) ) {
        const r = [...refs][0];
        if (r !== cur && cur && open.includes(cur) && (adds || pronoun)) { join([cur, r], [], act, time, hot, plainAdd, vessel); return; }
        cur = r; alone(cur, act, time, hot, verb, first, plainAdd); return;
      }
      // new things: into what is under way, or a start of their own?
      const fat = cur && cur.node.fat, pair = refs.size || pronoun || same && !fresh, stop = force === true || force === 'aside' && !pair;
      const attach = cur && open.includes(cur) && !stop && (pair && !(refs.size && !adds && !pronoun) || adds && !(fresh && BOWL.test(text)) || fat && !BOWL.test(text) || !first && !fresh && news.length);
      const base = new Set(refs); if (attach) base.add(cur);
      if (base.size && !(stop && !refs.size)) { force = false; join([...base], news, act, time, hot, plainAdd, vessel); return; }
      const onlyFat = /^(heat|melt|warm|add)$/.test(verb) && news.every((n) => /^(oil|butter|ghee|margarine|lard)$/.test(n.g.head));
      cur = start(step(act, time, hot, news, { fat: onlyFat, weak: onlyFat || plainAdd, adding: plainAdd }), { vessel }); force = false;
    }

    // a step on what is there already
    function alone(c, act, time, hot, verb, first, plainAdd) {
      const n = c.node;
      if (n.g || plainAdd || /^(arrange|assemble|serve|top|finish|garnish|season|sprinkle|dot)/.test(act)) return;
      if (n.weak || n.adding && !n.time && (hot || !first) || !first && !n.time && /^(add|stir|fold|mix|heat)( in)?$/.test(n.act) && hot || !n.time && n.hot && hot && /^(boil|heat|warm|cook|fry)$/.test(n.act)) {
        if (IDLE.has(verb) && !time) { n.weak = false; n.adding = false; n.act = verb; n.hot = n.hot && !n.fat; return; }
        Object.assign(n, { act, time, hot, weak: false, adding: false, fat: false }); return;
      }
      if (IDLE.has(verb) && !time || VAGUE.has(verb) && !time && n.hot) return;
      if (n.act.split(', ')[0] === act.split(', ')[0] && (!time || !n.time)) { n.time = n.time || time; return; }
      if (n.act.split(', ').pop() === act && !time) return;
      if (n.hot === hot && !n.time && !hot && n.act.split(', ').length < 4) { n.act += ', ' + act; n.time = time; return; }
      c.node = step(act, time, hot, [n]);
    }

    function join(comps, news, act, time, hot, plainAdd, vessel) {
      comps = comps.filter((c) => open.includes(c));
      const main = comps.includes(cur) && !cur.prep ? cur : comps.find((c) => !c.prep) || comps[0];
      const parts = [];
      open.filter((c) => comps.includes(c)).forEach((c) => { if (c.node.weak && !c.node.time) parts.push(...c.node.parts); else parts.push(c.node); });
      comps.forEach((c) => { if (c !== main) close(c); });
      const flat = main.node.weak;
      main.node = step(act, time, hot, parts.concat(news), { weak: plainAdd, adding: plainAdd });
      if (plainAdd && flat && main.node.parts.length === 0) main.node.weak = true;
      main.prep = false; if (vessel) main.vessel = vessel;
      cur = main;
      // adding to a step that is finished is a step of its own, until something is done to the lot
      if (plainAdd) main.node.weak = comps.length === 1 || true;
    }

    recipe.steps.forEach((st) => {
      let text = counted(alias(tidy(st.text))).replace(/^(?:step )?\d+[.):]\s*/i, '');
      let title = tidy(st.section || '').replace(/:$/, '');
      const t = text.match(/^((?:for|to make|make|prepare) (?:the |a )?[\w ,&'-]{2,40}?|[A-Z][\w '&-]{2,34}):\s+/i);
      if (t && t[1].split(' ').length < 7) { title = t[1]; text = text.slice(t[0].length); }
      else { const f = text.match(/^(?:For|To make) the ([\w ]{3,25}?)[,:]\s/i); if (f) title = f[1]; }
      if (title && title.toLowerCase() !== section) {
        section = title.toLowerCase();
        force = !/\b(?:assembl|serv|finish|bake|cook|combine|method|instruction|direction|together|note|tip|step|final|simmer|roast|fry)/i.test(section);
      }
      sentences(text).forEach((s, k, whole) => {
        // another way to do the same thing, and a step's own heading
        if (/^(?:or|alternatively)\b/i.test(s) || k === 0 && whole.length > 1 && /^(?:finish|assemble|start) the [\w ]{3,20}[.!]$/i.test(s)) return;
        if (/^(?:note|tip|n\.b|nb|storage|leftover|optional|variation|make ahead|can be made|this|these|you|if you|store|keep)\b/i.test(s) && !/\bif you\b.*\b(add|stir)\b/i.test(s)) return;
        clauses(s).forEach((c, i, all) => clause(c, i === 0, all.length > 1 ? (i && /^(?:un)?cover$/.test(all[i - 1].verb) ? all[i - 1].body : '') + c.lead + c.body : s));
      });
    });

    // what is left over
    if (!open.length) return { tree: null, missed: [], ings: ings.length };
    ings.forEach((g) => { if (g.uses.length === 1) g.uses[0].qty = g.qty || g.uses[0].qty; });
    const missed = ings.filter((g) => !g.uses.length), stray = missed.map((g) => leaf(g));
    let tree = open.length === 1 ? open[0].node : null;
    if (!tree) { const last = cur && open.includes(cur) ? cur : open[open.length - 1];
      const others = open.filter((c) => c !== last).map((c) => c.node);
      tree = last.node.weak || !last.node.time && !last.node.hot && /^(serve|assemble|combine|toss|mix|layer|fill)/.test(last.node.act) ? Object.assign(last.node, { parts: [...others, ...last.node.parts] }) : step('combine', '', false, [...others, last.node]); }
    const guessed = open.filter((c) => !c.prep).length > 1;
    if (tree.g) tree = step('prepare', '', false, [tree]);
    if (stray.length) tree = /^(serve|combine|finish|top)/.test(tree.act) && !tree.time ? Object.assign(tree, { parts: tree.parts.concat(stray) }) : step('finish', '', false, [tree, ...stray]);
    const narrow = (n) => { if (n.g) return n; n.parts = n.parts.map(narrow);
      const k = n.parts[0];
      if (n.parts.length === 1 && k.parts && !n.time && !n.hot && !k.hot && !k.time && (k.act + n.act).split(', ').length < 4) return Object.assign(k, { act: k.act + ', ' + n.act });
      return n; };
    tree = narrow(tree);
    const clean = (n) => n.g ? { name: n.name, qty: n.qty } : { act: n.act === 'add' && n.parts.length < 2 ? 'prepare' : n.act, time: n.time, hot: n.hot, parts: n.parts.map(clean) };
    return { tree: clean(tree), missed: missed.map((g) => g.name), guessed, ings: ings.length };
  }

  /* ---- pasted text ------------------------------------------------------------------------- */
  function paste(text) {
    const lines = text.split(/\n/).map((l) => l.replace(/\s+/g, ' ').trim()).filter(Boolean);
    const isI = (l) => /^(?:the )?ingredients?\b.{0,20}$/i.test(l), isM = (l) => /^(?:the )?(?:method|directions?|instructions?|preparation|steps|how to make.*|what to do)\b.{0,20}$/i.test(l);
    const a = lines.findIndex(isI), b = lines.findIndex((l, i) => i > a && isM(l));
    let ing, steps, before = a > 0 ? lines.slice(0, a) : [];
    if (b >= 0) { ing = lines.slice(a + 1, b); steps = lines.slice(b + 1); }
    else { // no headings: the short lines are ingredients, up to the first that reads as a sentence
      const body = lines.slice(a + 1), isStep = (l) => l.length > 45 && !/^[\d½¼¾⅓⅔]+\s?(?:g|ml|oz|cups?|tbsp|tsp)\b/i.test(l) || /^(?:step )?\d+[.)]\s/i.test(l);
      const k = body.findIndex(isStep); ing = k < 0 ? body : body.slice(0, k); steps = k < 0 ? [] : body.slice(k);
      if (a < 0 && ing.length && !/^[\d½¼¾⅓⅔•▢*-]/.test(ing[0])) before = ing.splice(0, 1);
    }
    if (a < 0 && b >= 0 && ing.length && !/^[\d½¼¾⅓⅔•▢*-]/.test(ing[0])) before = ing.splice(0, 1);
    steps = steps.filter((l) => !/^(?:step )?\d+[.):]?$/i.test(l));
    return { name: (before[0] || '').slice(0, 120), serves: before.slice(1).find((l) => /^(?:serves|makes|servings)/i.test(l)) || '', time: '', ingredients: ing.slice(0, 80), steps: steps.slice(0, 80).map((t) => ({ section: '', text: t })) };
  }

  /* ---- the outline ------------------------------------------------------------------------- */
  // "* bake | 20 min" is a step on the heat, "- mix | 2 min" one off it, "flour | 200 g" an
  // ingredient; what a step applies to is indented under it.
  function toText(tree) {
    const out = [], bit = (s) => String(s || '').replace(/[|\n]/g, '/');
    (function walk(n, d) { out.push('  '.repeat(d) + (n.parts ? (n.hot ? '* ' : '- ') + bit(n.act) + (n.time ? ' | ' + bit(n.time) : '') : bit(n.name) + (n.qty ? ' | ' + bit(n.qty) : ''))); (n.parts || []).forEach((p) => walk(p, d + 1)); })(tree, 0);
    return out.join('\n');
  }
  function fromText(text) {
    const top = { parts: [] }, stack = [{ d: -1, n: top }];
    text.split('\n').forEach((raw, i) => {
      if (!raw.trim()) return;
      const d = raw.replace(/\t/g, '  ').match(/^ */)[0].length, m = raw.trim().match(/^([*-]\s+)?([^|]*)(?:\|(.*))?$/), a = (m[2] || '').trim(), b = (m[3] || '').trim();
      const n = m[1] ? { act: a, time: b, hot: m[1][0] === '*', parts: [] } : { name: a, qty: b };
      while (stack[stack.length - 1].d >= d) stack.pop();
      const up = stack[stack.length - 1].n;
      if (!up.parts) throw new Error('Line ' + (i + 1) + ': only a step (* or -) can have things under it.');
      up.parts.push(n); stack.push({ d, n, line: i + 1 }); n.line = i + 1;
    });
    (function check(n) { if (n.parts && !n.parts.length) throw new Error(n === top ? 'There is nothing here yet.' : 'Line ' + n.line + ': the step “' + n.act + '” has nothing under it.'); (n.parts || []).forEach(check); })(top);
    if (top.parts.length > 1) throw new Error('Line ' + top.parts[1].line + ': everything has to sit under the first line, the last step of the recipe.');
    if (!top.parts[0].parts) throw new Error('The first line should be a step, beginning with * or -.');
    return top.parts[0];
  }

  /* ---- the table: table() in recipes/build.py, step for step ------------------------------- */
  const esc = (s) => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
  const text = (s) => esc(s).replace(/[\d½¼¾]+(?:–[\d½¼¾]+)? (?:min|ml|sec|hr|°C)|lid (?:on|off)/g, '<span class="nb">$&</span>');
  function table(tree) {
    const rows = [];
    function walk(t) {
      if (!t.parts) { rows.push([[0, '<th scope="row">' + text(t.name) + (t.qty ? ', <b' + (t.qty.length > 16 ? ' class="wrap-qty"' : '') + '>' + text(t.qty) + '</b>' : '') + '</th>']]); return [0, rows.length - 1, 1]; }
      const kids = t.parts.map(walk), col = 1 + Math.max(...kids.map((k) => k[0])), first = kids[0][1], n = kids.reduce((a, k) => a + k[2], 0), gaps = [];
      kids.forEach(([c, a, m]) => { const g = gaps[gaps.length - 1]; if (g && c === 0 && g[0] === 0) g[2] += m; else gaps.push([c, a, m]); });
      gaps.forEach(([c, a, m]) => { if (c < col - 1) rows[a].push([c + 1, '<td rowspan="' + m + '" colspan="' + (col - 1 - c) + '"></td>']); });
      rows[first].push([col, '<td class="' + (t.hot ? 'hot' : 'cold') + (n > 2 ? ' tall' : '') + '" rowspan="' + n + '"><div>' + text(t.act) + (t.time ? '<i>' + text(t.time) + '</i>' : '') + '</div></td>']);
      return [col, first, n];
    }
    walk(tree);
    return '<table><tbody>' + rows.map((r) => '<tr>' + r.sort((a, b) => a[0] - b[0]).map((c) => c[1]).join('') + '</tr>').join('') + '</tbody></table>';
  }
  const depth = (t) => t.parts ? 1 + Math.max(...t.parts.map(depth)) : 0;

  const api = { read, paste, toText, fromText, table, depth, ingredient, clauses };
  if (typeof module !== 'undefined' && module.exports) module.exports = api; else root.RecipeTree = api;
})(typeof window !== 'undefined' ? window : globalThis);
