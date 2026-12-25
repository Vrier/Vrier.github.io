#!/usr/bin/env python3
"""Recipe tables: the /recipes/ page and the recipe list in the homepage's Miscellaneous section.

To add or change a recipe, edit RECIPES, then run, from the repo root:
    python3 recipes/build.py
This writes recipes/index.html and the part of index.html between the "recipes" markers.
The styles are in recipes/recipes.css.

A recipe is a tree. hot() and cold() are steps, on and off the heat, applied to the
ingredients i() and the earlier steps they contain.
"""
import html, pathlib, re


def i(name, qty): return (name, qty)
def hot(act, time, *parts): return ("hot", act, time, parts)
def cold(act, time, *parts): return ("cold", act, time, parts)


B28 = "https://recipes.b28.dev/"
OPEN = "shakshuka"  # the recipe the homepage starts on

# id, name, serves, time on the card, time in the list, source, notes, tree
RECIPES = [
("kitchari", "Kitchari", "Serves 4, one saucepan", "50 min", "50 min", B28 + "kitchari/", "",
 cold("finish", "",
  hot("simmer, lid on", "25 min, low",
   hot("toast", "2 min",
    cold("rinse", "until clear", i("basmati rice", "100 g"), i("split mung dal", "100 g")),
    hot("fry", "1 min", i("ghee", "2 tbsp"), i("cumin seeds", "1 tsp"), i("black mustard seeds", "½ tsp"), i("ginger, minced", "1 tbsp")),
    i("ground turmeric", "½ tsp"), i("ground coriander", "1 tsp")),
   i("water", "950 ml"), i("coarse salt", "1½ tsp")),
  i("lemon juice", "1 tbsp"), i("fresh coriander", "2 tbsp"))),
("shakshuka", "Shakshuka", "Serves 4, one skillet", "45 min", "45 min", B28 + "shakshuka/",
 "Simmer the sauce until a spoon leaves a track in it. The eggs are ready when the whites are set and the yolks still loose. Serve from the pan with bread.",
 hot("poach, lid on", "8 min",
  hot("simmer", "15 min",
   hot("toast", "1 min",
    hot("soften", "10 min", i("olive oil", "3 tbsp"), i("red peppers, in strips", "2"), i("onion, sliced", "1")),
    i("garlic, sliced", "4 cloves"), i("ground cumin", "2 tsp"), i("sweet paprika", "2 tsp"), i("caraway, crushed", "½ tsp"), i("harissa", "1 tbsp")),
   i("tinned tomatoes, crushed", "800 g"), i("coarse salt", "1½ tsp"), i("sugar", "½ tsp")),
  i("eggs, cracked into wells", "6"), i("feta, crumbled", "115 g"), i("black pepper", "½ tsp"))),
("one-pot-pasta", "One-pot pasta", "Serves 4, one deep skillet", "30 min", "30 min", B28 + "one-pot-pasta/",
 "Stir every couple of minutes, along the bottom of the pan. The original uses Parmesan, which is made with animal rennet; a vegetarian hard cheese goes in the same way.",
 cold("beat in", "off the heat",
  hot("simmer, stirring", "12 min",
   hot("simmer", "2 min",
    hot("soften", "3 min", i("olive oil", "3 tbsp"), i("garlic, sliced", "6 cloves"), i("chilli flakes", "½ tsp")),
    i("tinned tomatoes, crushed", "800 g"), i("water", "600 ml"), i("coarse salt", "2 tsp")),
   i("spaghetti", "340 g")),
  i("Parmesan-style cheese", "65 g"), i("basil, torn", "a handful"), i("olive oil", "1 tbsp"), i("black pepper", "½ tsp"))),
("tortilla", "Tortilla española", "Serves 4, one nonstick skillet", "1 hr", "1 hr", B28 + "tortilla-espanola/",
 "Fry the potato and onion without browning. Keep back a spoonful of the drained oil for the pan. To flip, turn the tortilla out onto a plate and slide it back in raw side down.",
 cold("rest", "5 min",
  hot("flip, cook", "4 min",
   hot("cook, low", "8 min",
    cold("mix, stand", "10 min",
     hot("fry gently, drain", "20 min", i("potatoes, sliced thin", "700 g"), i("onion, sliced thin", "1"), i("olive oil", "360 ml")),
     cold("beat", "", i("eggs", "6"), i("coarse salt", "1½ tsp"))))))),
("dal-tadka", "Dal tadka", "Serves 4, a pot and a small pan", "1 hr", "1 hr", B28 + "dal-tadka/",
 "Top up the water if the dal thickens too much.",
 cold("finish", "",
  hot("combine, simmer", "5 min",
   cold("whisk smooth", "", hot("simmer", "45 min", i("toor dal, rinsed", "200 g"), i("water", "950 ml"), i("ground turmeric", "½ tsp"), i("coarse salt", "1 tsp"))),
   hot("cook", "6 min",
    hot("fry", "1 min", i("ghee", "3 tbsp"), i("cumin seeds", "1 tsp"), i("dried red chillies", "2")),
    i("onion, chopped", "1 small"), i("ginger-garlic paste", "1 tbsp"), i("tomato, chopped", "1"))),
  i("fresh coriander", "2 tbsp"), i("lemon juice", "1 tbsp"))),
("chana-masala", "Chana masala", "Serves 6", "2 hr plus an overnight soak", "2 hr + soak", B28 + "chana-masala/",
 "Lift the chickpeas out of their water and add them to the sauce with 240 ml of that liquid.",
 hot("combine, simmer", "15 min",
  hot("simmer", "1 hr 30 min", cold("soak", "overnight", i("dried chickpeas", "400 g")), i("water", "1.4 litres"), i("coarse salt", "1 tbsp")),
  hot("simmer", "until jammy",
   hot("stir in", "",
    hot("fry", "", i("ghee", "3 tbsp"), i("onion, chopped fine", "1"), i("garlic, grated", "4 cloves"), i("ginger, grated", "1 tbsp")),
    i("ground coriander", "2 tsp"), i("ground cumin", "2 tsp"), i("amchur", "1 tsp"), i("garam masala", "1 tsp")),
   i("crushed tomatoes", "400 g")))),
("cuban-black-beans", "Cuban black beans", "Serves 6, a pot and a skillet", "2 hr 15 min plus an overnight soak", "2 hr 15 + soak", B28 + "cuban-black-beans/",
 "Add the vinegar only once the beans are soft, since acid keeps the skins firm. Take the bay leaves out at the end.",
 cold("season", "",
  hot("combine, simmer", "30 min, lid off",
   hot("simmer", "1 hr 30 min", cold("soak", "overnight", i("dried black beans", "450 g")), i("water", "1.9 litres"), i("bay leaves", "2")),
   hot("toast", "1 min",
    hot("sweat", "10 min", i("olive oil", "60 ml"), i("green pepper", "1"), i("onion", "1"), i("garlic", "5 cloves")),
    i("ground cumin", "1½ tsp"), i("dried oregano", "1 tsp"))),
  i("dry white wine", "2 tbsp"), i("cider vinegar", "1 tbsp"), i("coarse salt", "2 tsp"))),
("kanelbullar", "Kanelbullar", "Makes 16 to 20 buns", "allow 6 hr, mostly rising", "6 hr", "https://visitsweden.com/what-to-do/food-drink/recipes/cinnamon-buns-recipe/",
 "Half of the original batch. Dissolve the yeast in the milk first; 7 g of instant yeast does the same job. Kneading times are for a mixer: by hand, allow 10 and 15 min. Roll to about 30 × 60 cm, spread with the filling, fold the long side in thirds, cut 2 cm strips and knot them. After the cool prove, leave at room temperature until doubled. The original says to bake until golden, so check from 7 min.",
 hot("brush, sprinkle, bake", "225 °C, 8–10 min",
  cold("prove somewhere cool", "4–5 hr",
   cold("roll, spread, fold, cut, twist", "",
    cold("knead", "10 min",
     cold("knead, rise", "5 min, then 30 min", i("fresh yeast", "25 g"), i("whole milk", "125 ml"), i("caster sugar", "50 g"), i("plain flour", "175 g")),
     i("whole milk", "125 ml"), i("sugar", "75 g"), i("butter, in pieces", "100 g"), i("salt", "5 g"), i("plain flour", "375 g"), i("egg, beaten", "half"), i("ground cardamom", "1½ tbsp")),
    cold("mix", "", i("soft butter", "100 g"), i("caster sugar", "100 g"), i("cinnamon", "1½ tbsp"), i("salt", "a pinch")))),
  i("egg, beaten", "other half"), i("pearl sugar", "to taste"))),
]


def text(s):
    """Escape, and keep a number with its unit."""
    return re.sub(r"\d+ (?:min|ml)|lid (?:on|off)", lambda m: f'<span class="nb">{m[0]}</span>', html.escape(s, quote=False))


def table(tree):
    rows = []

    def walk(t):
        """Lay out t; return its column, first row and number of rows."""
        if len(t) == 2:
            rows.append([(0, f'<th scope="row">{text(t[0])}, <b>{text(t[1])}</b></th>')])
            return 0, len(rows) - 1, 1
        cls, act, time, parts = t
        kids = [walk(p) for p in parts]
        col, first, n = 1 + max(k[0] for k in kids), kids[0][1], sum(k[2] for k in kids)
        gaps = []  # blank boxes between a part and this step; neighbouring ingredients share one
        for c, a, m in kids:
            if gaps and c == 0 == gaps[-1][0]:
                gaps[-1][2] += m
            else:
                gaps.append([c, a, m])
        for c, a, m in gaps:
            if c < col - 1:
                rows[a].append((c + 1, f'<td rowspan="{m}" colspan="{col - 1 - c}"></td>'))
        cls += " tall" if n > 2 else ""
        rows[first].append((col, f'<td class="{cls}" rowspan="{n}"><div>{text(act)}{f"<i>{text(time)}</i>" if time else ""}</div></td>'))
        return col, first, n

    walk(tree)
    return "<table><tbody>" + "".join("<tr>" + "".join(c for _, c in sorted(r)) + "</tr>" for r in rows) + "</tbody></table>"


def card(r, level, attrs=""):
    rid, name, serves, time, *_, tree = r
    return (f'<article class="rec-card"{attrs}><h{level} class="rec-title">{name}</h{level}>'
            f'<p class="rec-meta"><b>{serves}</b><span>{time}</span></p>{table(tree)}</article>')


INTRO = ('Tabular Recipe Notation from '
         '<a href="https://www.cookingforengineers.com/" target="_blank" rel="noopener">Cooking for Engineers</a>.')


def homepage():
    links = "\n".join(
        f'              <li><a href="recipes/#{r[0]}" data-recipe="{r[0]}"{" aria-current=\"true\"" if r[0] == OPEN else ""}>{r[1]}<span>{r[4]}</span></a></li>' for r in RECIPES)
    cards = "\n".join("            " + card(r, 4, f' id="recipe-{r[0]}"' + ("" if r[0] == OPEN else " hidden")) for r in RECIPES)
    return f"""      <div class="misc-part">
        <h3>Recipe tables</h3>
        <div class="misc-rec">
          <div class="misc-rtext">
            <p class="misc-gdesc">{INTRO}</p>
            <ul class="misc-rlist" aria-label="Recipes">
{links}
            </ul>
            <a class="misc-refs" href="recipes/">All recipes, with notes →</a>
          </div>
          <div class="misc-rcards" aria-live="polite">
{cards}
          </div>
        </div>
      </div>
"""


PAGE_CSS = """
  :root{--paper:oklch(0.986 0.004 95);--ink:oklch(0.245 0.012 260);--ink-soft:oklch(0.44 0.012 260);--rule:oklch(0.885 0.008 260);
    --rule-strong:oklch(0.8 0.01 260);--accent:oklch(0.55 0.15 33);--accent-deep:oklch(0.46 0.14 33);--accent-soft:oklch(0.95 0.03 45);
    --sans:"Space Grotesk",system-ui,sans-serif;--serif:"Newsreader",Georgia,serif;--mono:"JetBrains Mono",ui-monospace,monospace;}
  *{box-sizing:border-box;}
  body{margin:0;background:var(--paper);color:var(--ink);font-family:var(--serif);font-size:1.08rem;line-height:1.55;-webkit-font-smoothing:antialiased;}
  .wrap{max-width:820px;margin:0 auto;padding-inline:clamp(20px,5vw,48px);}
  header{border-bottom:1px solid var(--rule);}
  header .wrap{display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:4px 20px;min-height:64px;padding-block:10px;}
  header a{text-decoration:none;color:var(--ink);}
  header b{font-family:var(--sans);font-weight:600;font-size:1.02rem;letter-spacing:-0.01em;}
  header .back{font-family:var(--mono);font-size:0.78rem;color:var(--ink-soft);padding:6px 0;}
  main{padding-block:clamp(36px,6vw,64px) 72px;}
  h1{font-family:var(--sans);font-weight:600;font-size:clamp(1.9rem,5vw,2.6rem);letter-spacing:-0.025em;line-height:1.1;margin:0 0 18px;}
  .intro{margin:0 0 12px;color:var(--ink-soft);}
  .intro a,.src a,.credit a{color:var(--accent-deep);text-underline-offset:2px;text-decoration-color:var(--rule-strong);}
  .intro a:hover,.src a:hover,.credit a:hover{text-decoration-color:var(--accent);}
  .jump{display:flex;flex-wrap:wrap;gap:8px;margin:22px 0 40px;font-family:var(--mono);font-size:0.78rem;}
  .jump a{color:var(--ink);text-decoration:none;border:1px solid var(--rule-strong);padding:8px 11px;}
  .jump a:hover{background:var(--accent-soft);border-color:var(--accent);}
  .recipe{margin-bottom:52px;scroll-margin-top:16px;}
  .note{margin:14px 0 0;font-size:1rem;}
  .src{margin:8px 0 0;font-family:var(--mono);font-size:0.78rem;}
  .credit{border-top:1px solid var(--rule);padding-top:20px;margin:0;font-size:0.98rem;color:var(--ink-soft);}
  :focus-visible{outline:2px solid var(--accent-deep);outline-offset:3px;}
  @media print{header,.jump,.src{display:none;}.recipe{break-inside:avoid;}}
"""


def page():
    jump = "\n".join(f'      <a href="#{r[0]}">{r[1]}</a>' for r in RECIPES)
    body = "\n".join(
        f'    <section class="recipe" id="{r[0]}">{card(r, 2)}'
        + (f'<p class="note">{html.escape(r[6], quote=False)}</p>' if r[6] else "")
        + f'<p class="src"><a href="{r[5]}" target="_blank" rel="noopener" aria-label="Original recipe, {r[1]}">Original recipe ↗</a></p></section>' for r in RECIPES)
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Recipe tables. Thomas Stephen</title>
<meta name="description" content="Vegetarian recipes laid out as tables, with each step spanning the ingredients it applies to.">
<link rel="canonical" href="https://www.tstephen.com/recipes/">
<link rel="icon" type="image/png" href="../images/favicon.png">
<link rel="apple-touch-icon" href="../images/apple-touch-icon.png">
<link rel="stylesheet" href="../fonts/fonts.css">
<link rel="stylesheet" href="recipes.css">
<!-- Generated by recipes/build.py: edit that file and rebuild. -->
<style>{PAGE_CSS}</style>
</head>
<body>
<header><div class="wrap"><a href="../"><b>Thomas Stephen</b></a><a class="back" href="../#misc">← Miscellaneous</a></div></header>
<main>
  <div class="wrap">
    <h1>Recipe tables</h1>
    <p class="intro">{INTRO}</p>
    <p class="intro">Coarse salt means kosher or flaky salt. With fine table salt, start with half and season to taste.</p>
    <p class="intro"><a href="make/">Make your own →</a></p>
    <nav class="jump" aria-label="Recipes">
{jump}
    </nav>
{body}
    <p class="credit">Kanelbullar adapted from <a href="{RECIPES[-1][5]}" target="_blank" rel="noopener">Lisa Lemke’s recipe for Visit Sweden</a>. The other recipes are adapted from <a href="{B28}" target="_blank" rel="noopener">recipes.b28.dev</a> by John Chen, under the <a href="LICENSE-recipes.txt">MIT licence</a>.</p>
  </div>
</main>
</body>
</html>
"""


if __name__ == "__main__":
    here = pathlib.Path(__file__).resolve().parent
    (here / "index.html").write_text(page(), encoding="utf-8")
    home = here.parent / "index.html"
    s = home.read_text(encoding="utf-8")
    start, end = "<!-- recipes start: generated by recipes/build.py; edit that file and rebuild -->\n", "<!-- recipes end -->"
    assert s.count(start) == 1 and s.count(end) == 1, "recipes markers missing from index.html"
    home.write_text(s[:s.index(start) + len(start)] + homepage() + s[s.index(end):], encoding="utf-8")
    print(f"wrote recipes/index.html and the homepage list: {len(RECIPES)} recipes")
