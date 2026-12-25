#!/usr/bin/env python3
"""Build the CV page and PDF from cv/cv.yml.

From the repo root:
    python3 cv/build.py            # writes cv/index.html, files/Thomas-Stephen-CV.pdf,
                                   # and the CV parts of index.html (Teaching, Talks list, short CV)
    python3 cv/build.py --no-pdf   # everything except the PDF

Needs PyYAML, and Playwright with a Chromium browser for the PDF.
Set CHROME=/path/to/chrome to print with an installed Chrome instead.
"""
import argparse
import html
import os
import pathlib
import re
import sys
import tempfile

import yaml

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "cv" / "cv.yml"
OUT_HTML = ROOT / "cv" / "index.html"
HOME = ROOT / "index.html"
OUT_PDF = ROOT / "files" / "Thomas-Stephen-CV.pdf"
PDF_HREF = "../files/Thomas-Stephen-CV.pdf"
SITE = "https://www.tstephen.com"


# ---------------------------------------------------------------- text helpers

def inline(text, root=".."):
    """Escape text, then apply *italic*, **bold**, ~sub~ and [label](url).

    Site links (/files/...) are made relative: root ".." for /cv/, "." for the homepage."""
    s = html.escape(str(text), quote=False)

    def link(m):
        label, url = m.group(1), m.group(2)
        if url.startswith("/"):
            url = root + url
        attrs = ' target="_blank" rel="noopener"' if url.startswith("http") else ""
        return f'<a href="{url.replace(chr(34), "%22")}"{attrs}>{label}</a>'

    s = re.sub(r"\[([^\]]+)\]\(([^)\s]+)\)", link, s)
    s = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", s)
    s = re.sub(r"\*(.+?)\*", r"<em>\1</em>", s)
    s = re.sub(r"~(.+?)~", r"<sub>\1</sub>", s)
    return s


def dates(text):
    return re.sub(r"(\d{4})\s*-\s*(\d{4}|present)", "\\1–\\2", str(text or ""))


def plain(text):
    """Text without markup, for attributes and the page title."""
    s = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", str(text))
    return re.sub(r"[*~]", "", s)


# ---------------------------------------------------------------- blocks

def row(item):
    """A dated line, as the old LaTeX CV's cvhonor: date | **title**, detail | place."""
    text = f'<span class="what">{inline(item["what"])}</span>' if item.get("what") else ""
    if item.get("detail"):
        sep = html.escape(item.get("sep", ","))
        text += f'<span class="sep">{sep}</span> <span class="detail">{inline(item["detail"])}</span>'
    if item.get("topics"):
        text += f'<span class="topics">{" · ".join(inline(t) for t in item["topics"])}</span>'
    if item.get("notes"):
        text += '<ul class="notes">' + "".join(f"<li>{inline(n)}</li>" for n in item["notes"]) + "</ul>"
    where = f'<div class="where">{inline(item["where"])}</div>' if item.get("where") else '<div class="where"></div>'
    return (f'<div class="row"><div class="when">{html.escape(dates(item.get("when")))}</div>'
            f'<div class="body">{text}</div>{where}</div>')


def entry(item):
    """An entry as the old LaTeX CV's cventry: institution and place, then role and dates, then notes."""
    notes = ""
    if item.get("notes"):
        notes = '<ul class="notes">' + "".join(f"<li>{inline(n)}</li>" for n in item["notes"]) + "</ul>"
    return (f'<div class="entry"><div class="e-org">{inline(item.get("where", ""))}</div>'
            f'<div class="e-place">{inline(item.get("place", ""))}</div>'
            f'<div class="e-pos">{inline(item.get("what", ""))}</div>'
            f'<div class="e-date">{html.escape(dates(item.get("when")))}</div>{notes}</div>')


def slide_links(t, root=".."):
    """The PDFs of a talk's slides: `slides` in cv.yml is one path, or a label and a path for each part.

    A missing file stops the build. A large one has its size beside it."""
    s = t.get("slides")
    if not s:
        return ""
    out = []
    for label, path in (s if isinstance(s, dict) else {"Slides": s}).items():
        f = ROOT / path.lstrip("/")
        if not f.is_file():
            sys.exit(f"cv.yml links slides that are not there: {path}")
        size = f.stat().st_size / 1e6
        shown = f"{label} ({size:.0f} MB)" if size > 10 else label
        name = shown if label == "Slides" else f"{shown} slides"
        out.append(f'<a href="{root}{path}" aria-label="{html.escape(name)}, {html.escape(plain(t["title"]))}, PDF">{html.escape(shown)}</a>')
    return ("Slides: " if isinstance(s, dict) else "") + " ".join(out)


def talks(items):
    """Talks as the old LaTeX CV's cvpub lines: **Event** Year. Title, with co-authors, venue."""
    out = []
    for t in items:
        co = f', with {inline(t["with"])}' if t.get("with") else ""
        at = f', {inline(t["where"])}' if t.get("where") else ""
        sl = f' <span class="slides">{slide_links(t)}</span>' if t.get("slides") else ""
        out.append(f'<p class="pub"><b>{inline(t["event"])}</b> {html.escape(str(t.get("when", "")))}. '
                   f'<span class="tt">{inline(t["title"])}</span>{co}{at}{sl}</p>')
    return '<div class="pubs">' + "".join(out) + "</div>"


def on_cv(items):
    """Items for the CV page and PDF: an item marked `cv: false` shows on the homepage only."""
    return [i for i in items if i.get("cv", True) is not False]


def block(node, level=0):
    out = []
    if node.get("items"):
        items = on_cv(node["items"])
        if node.get("layout") == "talks":
            out.append(talks(items))
        elif node.get("layout") == "entries":
            out.append('<div class="entries">' + "".join(entry(i) for i in items) + "</div>")
        elif node.get("layout") == "inline":
            lis = "".join(f'<li>{inline(i["what"])}' + (f' <span class="detail">{inline(i["detail"])}</span>' if i.get("detail") else "") + "</li>"
                          for i in items)
            out.append(f'<div class="rows"><div class="row"><div class="when"></div><div class="body"><ul class="inline-list">{lis}</ul></div><div class="where"></div></div></div>')
        else:
            out.append('<div class="rows">' + "".join(row(i) for i in items) + "</div>")
    for g in node.get("groups", []):
        tag = "h3" if level == 0 else "h4"
        out.append(f'<div class="group lvl{level}"><{tag}>{inline(g["title"])}</{tag}>{block(g, level + 1)}</div>')
    return "".join(out)


# ---------------------------------------------------------------- page

CSS = """
/* After his old LaTeX CV (Awesome-CV, academic-cv.cls): Roboto Thin name, Source Sans 3 text,
   black and greys, ruled section titles, institution and place over role and dates. */
:root{--ink:#000;--gray:#5d5d5d;--light:#999;--rule:#5d5d5d;--paper:#fff;
--sans:"Source Sans 3","Source Sans Pro",system-ui,sans-serif;--head:"Roboto","Source Sans 3",system-ui,sans-serif;
--maxw:860px;--gutter:clamp(18px,5vw,48px);--datecol:5.2em;--gap:0.45cm}
sub,sup{line-height:0;font-size:.72em}
*{box-sizing:border-box}
html{scroll-behavior:smooth;scroll-padding-top:72px}
.skip{position:absolute;left:12px;top:-64px;z-index:300;background:var(--ink);color:#fff;padding:10px 14px;border-radius:4px;font:400 .9rem var(--sans);text-decoration:none}
.skip:focus{top:12px}
a:focus-visible,button:focus-visible{outline:2px solid var(--ink);outline-offset:3px}
@media (prefers-reduced-motion:reduce){html{scroll-behavior:auto}}
body{margin:0;background:var(--paper);color:var(--ink);font-family:var(--sans);font-weight:400;
font-size:clamp(1rem,0.3vw + 0.94rem,1.08rem);line-height:1.42;-webkit-font-smoothing:antialiased}
a{color:inherit}
.wrap{max-width:var(--maxw);margin:0 auto;padding-inline:var(--gutter)}
header.site{position:sticky;top:0;z-index:50;background:rgba(255,255,255,.94);backdrop-filter:blur(8px);border-bottom:1px solid #e3e3e3}
header.site .wrap{max-width:1120px}
.bar{display:flex;align-items:center;justify-content:space-between;gap:6px 18px;min-height:56px;flex-wrap:wrap}
.brand{display:flex;align-items:baseline;gap:10px;text-decoration:none}
.brand b{font-weight:600;font-size:1.02rem}
.brand .tag{font-variant-caps:all-small-caps;letter-spacing:.04em;color:var(--gray)}
nav.secnav{display:flex;gap:2px;align-items:center}
nav.secnav a{font-variant-caps:all-small-caps;letter-spacing:.04em;font-size:1.02rem;text-decoration:none;color:var(--gray);
padding:6px 9px;border-bottom:1.5px solid transparent;white-space:nowrap}
nav.secnav a:hover{color:var(--ink)}
nav.secnav a.active{color:var(--ink);border-bottom-color:var(--ink)}
/* header */
.intro{text-align:center;padding-block:clamp(34px,6vw,60px) 6px}
h1.name{font-family:var(--head);font-weight:100;font-size:clamp(2.3rem,6vw,3.4rem);line-height:1.05;margin:0 0 10px;color:var(--ink)}
.pos{font-variant-caps:small-caps;font-size:1.04rem;letter-spacing:.02em;margin:0 auto 10px;line-height:1.4;text-wrap:balance}
.pos .dot{margin:0 .55em}
ul.contact{list-style:none;margin:0;padding:0;display:flex;flex-wrap:wrap;justify-content:center;gap:4px 0;font-family:var(--head);font-size:.86rem}
ul.contact li{display:inline-flex;align-items:center}
ul.contact li+li::before{content:"|";margin:0 .9em;color:var(--ink)}
ul.contact a{text-decoration:none;display:inline-flex;align-items:center;gap:.35em;padding:3px 0}
ul.contact a:hover{text-decoration:underline}
ul.contact svg{width:.95em;height:.95em;fill:currentColor;flex:none}
.actions{display:flex;flex-wrap:wrap;align-items:center;justify-content:center;gap:10px 18px;margin-top:18px}
.btn{font-weight:600;font-size:.92rem;text-decoration:none;color:var(--ink);border:1px solid var(--ink);padding:7px 16px;border-radius:3px;display:inline-flex;gap:8px;align-items:center}
.btn:hover{background:var(--ink);color:#fff}
.upd{font-variant-caps:all-small-caps;letter-spacing:.04em;color:var(--gray)}
/* sections */
main section{padding-top:clamp(18px,3vw,26px)}
.sec-head{margin:0 0 8px}
.sec-title{display:flex;align-items:baseline;gap:.3em;font-weight:400;font-size:1.55rem;line-height:1.2;margin:0}
.sec-title::after{content:"";flex:1;border-bottom:.9pt solid var(--rule);transform:translateY(-.28em)}
.group{margin-top:10px}
.group h3{font-variant-caps:small-caps;font-weight:400;font-size:1.3rem;letter-spacing:.02em;margin:10px 0 4px;line-height:1.2}
.group.lvl1 h4{font-weight:400;font-size:1.12rem;color:var(--gray);margin:10px 0 4px}
/* entries: education, employment */
.entries{display:flex;flex-direction:column;gap:12px;margin-top:4px}
.entry{display:grid;grid-template-columns:1fr auto;column-gap:1em}
.e-org{font-weight:700}
.e-place,.e-date{font-weight:300;font-style:italic;text-align:right;white-space:nowrap}
.e-pos{font-variant-caps:small-caps;letter-spacing:.015em}
.entry ul.notes{grid-column:1 / -1}
ul.notes{margin:3px 0 0;padding:0;list-style:none;font-weight:300}
ul.notes li{position:relative;padding-left:1.1em;margin:1px 0}
ul.notes li::before{content:"•";position:absolute;left:.2em}
/* dated rows: teaching, organisation */
.rows{display:flex;flex-direction:column;gap:3px;margin-top:4px}
.row{display:grid;grid-template-columns:var(--datecol) 1fr auto;column-gap:var(--gap);align-items:baseline}
.row .when{text-align:right;white-space:nowrap}
.row .what{font-weight:600}
.row .sep{color:var(--gray)}
.row .topics{display:block;font-weight:300}
.row .where{font-weight:300;font-style:italic;color:var(--gray);text-align:right;white-space:nowrap}
.inline-list{list-style:none;margin:0;padding:0;display:flex;flex-wrap:wrap;font-weight:600}
.inline-list li+li::before{content:"·";margin:0 .6em;color:var(--gray);font-weight:400}
.inline-list .detail{font-weight:400}
.body a,.pub a,.entry a{text-decoration-color:#bbb;text-underline-offset:2px}
.body a:hover,.pub a:hover,.entry a:hover{text-decoration-color:var(--ink)}
/* presentations */
.pubs{margin-top:6px}
.pub{margin:0 0 6px;padding-left:.7cm;text-indent:-.7cm}
.pub b{font-weight:700}
footer{margin-top:40px;border-top:1px solid #e3e3e3;padding-block:22px}
.foot{display:flex;flex-wrap:wrap;gap:10px;justify-content:space-between;font-variant-caps:all-small-caps;letter-spacing:.04em;color:var(--gray)}
@media screen and (max-width:900px){
  .bar{min-height:0;padding-top:10px}
  nav.secnav{order:3;width:100%;overflow-x:auto;padding-bottom:6px;scrollbar-width:none}
  nav.secnav::-webkit-scrollbar{display:none}
  html{scroll-padding-top:110px}
}
@media screen and (max-width:620px){
  .row{grid-template-columns:1fr;row-gap:0}
  .row .when{text-align:left;color:var(--gray);font-size:.92em}
  .row .when:empty,.row .where:empty{display:none}
  .row .where{text-align:left}
  .inline-list{flex-direction:column;gap:2px}
  .inline-list li+li::before{display:none}
  ul.contact li+li::before{content:none}
  ul.contact li{margin:0 .6em}
}
.slides{font-family:var(--mono);font-size:.78rem;white-space:nowrap;}
@media print{.slides{display:none;}}
@media print{
  :root{--datecol:1.75cm}
  body{font-size:10pt;line-height:1.26}
  header.site,footer,.actions,.skip{display:none!important}
  .wrap{max-width:none;padding:0}
  .intro{padding:0 0 1pt}
  h1.name{font-size:28pt;margin:0 0 6pt}
  .pos{font-size:10pt;margin:0 0 5pt}
  ul.contact{font-size:8pt}
  ul.contact li+li::before{margin:0 1em}
  main section{padding-top:8.5pt}
  .sec-head{margin:0 0 5pt;break-after:avoid}
  .sec-title{font-size:14pt}
  .group{margin-top:3pt}
  .group h3{font-size:12pt;margin:4pt 0 2pt;break-after:avoid}
  .group.lvl1 h4{font-size:11pt;margin:5pt 0 3pt;break-after:avoid}
  .entries{gap:6pt;margin-top:2pt}
  .entry,.row,.pub{break-inside:avoid}
  ul.notes{margin-top:1pt;font-size:9.5pt}
  ul.notes li{margin:0}
  .rows{gap:1.4pt;margin-top:2pt}
  .pubs{margin-top:3pt}
  .pub{margin:0 0 3.5pt}
  a{text-decoration:none}
}
"""

SCRIPT = """
(function(){
  if(!('IntersectionObserver' in window))return;
  var links={};
  document.querySelectorAll('nav.secnav a').forEach(function(a){links[a.getAttribute('href').slice(1)]=a;});
  var obs=new IntersectionObserver(function(entries){
    entries.forEach(function(e){
      if(!e.isIntersecting)return;
      Object.keys(links).forEach(function(k){links[k].classList.remove('active');});
      if(links[e.target.id])links[e.target.id].classList.add('active');
    });
  },{rootMargin:'-40% 0px -55% 0px'});
  document.querySelectorAll('main section[id]').forEach(function(s){obs.observe(s);});
})();
"""

# Fonts are served from the site itself (fonts/, see fonts/fonts.css); nothing loads from Google.
FONT_LINKS = """<link rel="preload" href="../fonts/SourceSans3VF-Upright.ttf.woff2" as="font" type="font/woff2" crossorigin>
<link rel="preload" href="../fonts/roboto-latin-100-normal.woff2" as="font" type="font/woff2" crossorigin>
<link rel="stylesheet" href="../fonts/fonts.css">"""


# Contact icons, after the Font Awesome ones in the old LaTeX CV (drawn here, no icon font).
ICONS = {
    "phone": '<svg viewBox="0 0 24 24" aria-hidden="true"><path fill-rule="evenodd" d="M8 1.5h8A2.5 2.5 0 0 1 18.5 4v16a2.5 2.5 0 0 1-2.5 2.5H8A2.5 2.5 0 0 1 5.5 20V4A2.5 2.5 0 0 1 8 1.5zM7.5 5v12.5h9V5zm4.5 14a1.25 1.25 0 1 0 0 2.5 1.25 1.25 0 0 0 0-2.5z"/></svg>',
    "email": '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M2 5.5h20v1.2l-10 6.4L2 6.7z"/><path d="M2 9.1l10 6.4 10-6.4v9.4H2z"/></svg>',
    "web": '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M12 2.5 1.5 11.2l1.3 1.5L4.5 11.3V21.5h6v-6h3v6h6V11.3l1.7 1.4 1.3-1.5z"/></svg>',
    "orcid": '<svg viewBox="0 0 24 24" aria-hidden="true"><path fill-rule="evenodd" d="M12 1a11 11 0 1 1 0 22 11 11 0 0 1 0-22zM7 9.4v8.6h1.9V9.4zm.95-3.6a1.15 1.15 0 1 0 0 2.3 1.15 1.15 0 0 0 0-2.3zM10.7 9.4V18h3.1c2.6 0 4.3-1.8 4.3-4.3s-1.7-4.3-4.3-4.3zm1.9 1.7h1.1c1.5 0 2.5 1 2.5 2.6s-1 2.6-2.5 2.6h-1.1z"/></svg>',
}


def page(cv):
    c = cv["contact"]
    phone_href = "tel:" + re.sub(r"[^\d+]", "", c["phone"])
    contact = (f'<li><a href="{phone_href}">{ICONS["phone"]}{html.escape(c["phone"])}</a></li>'
               f'<li><a href="mailto:{c["email"]}">{ICONS["email"]}{html.escape(c["email"])}</a></li>'
               f'<li><a href="https://{c["website"]}">{ICONS["web"]}{html.escape(c["website"])}</a></li>')
    if c.get("orcid"):
        contact += f'<li><a href="https://orcid.org/{c["orcid"]}">{ICONS["orcid"]}ORCID {html.escape(c["orcid"])}</a></li>'
    nav = "".join(f'<a href="#{s["id"]}">{html.escape(s.get("nav", plain(s["title"])))}</a>' for s in cv["sections"])
    sections = "".join(
        f'<section id="{s["id"]}"><div class="wrap"><div class="sec-head">'
        f'<h2 class="sec-title">{inline(s["title"])}</h2></div>{block(s)}</div></section>'
        for s in cv["sections"])
    name = plain(cv["name"])
    updated = html.escape(cv["updated"])
    year = re.search(r"\d{4}", cv["updated"]).group(0)
    return f"""<!DOCTYPE html>
<html lang="en-GB">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>Thomas Stephen: Curriculum Vitae</title>
<meta name="description" content="Curriculum vitae of {html.escape(name)}: education, employment, teaching, organisation and presentations.">
<link rel="canonical" href="{SITE}/cv/">
<meta property="og:type" content="website">
<meta property="og:site_name" content="Thomas Stephen">
<meta property="og:title" content="Thomas Stephen: Curriculum Vitae">
<meta property="og:description" content="Curriculum vitae of {html.escape(name)}: education, employment, teaching, organisation and presentations.">
<meta property="og:url" content="{SITE}/cv/">
<meta property="og:image" content="{SITE}/images/preview.jpg">
<meta property="og:image:width" content="1200">
<meta property="og:image:height" content="630">
<meta property="og:image:alt" content="Thomas Stephen, Fellow in Linguistics, Trinity College Dublin">
<meta name="twitter:card" content="summary_large_image">
<link rel="icon" type="image/png" href="../images/favicon.png">
{FONT_LINKS}
<style>{CSS}</style>
</head>
<body>
<a class="skip" href="#main">Skip to content</a>
<!-- Generated by cv/build.py from cv/cv.yml. Edit cv.yml and rebuild; do not edit this file. -->
<header class="site">
  <div class="wrap bar">
    <a class="brand" href="../"><b>Thomas Stephen</b><span class="tag">Curriculum Vitae</span></a>
    <nav class="secnav" aria-label="Sections">{nav}</nav>
  </div>
</header>
<main id="main">
  <div class="wrap intro">
    <h1 class="name">{inline(cv["name"])}</h1>
    <p class="pos">{inline(cv["position"])}</p>
    <ul class="contact">{contact}</ul>
    <div class="actions">
      <a class="btn" href="{PDF_HREF}" download>Download PDF <span class="ar">↓</span></a>
      <span class="upd">Updated {updated}</span>
    </div>
  </div>
  {sections}
</main>
<footer>
  <div class="wrap foot">
    <span>© {year} Thomas Stephen</span>
    <span>Curriculum Vitae · Updated {updated}</span>
  </div>
</footer>
<script>{SCRIPT}</script>
</body>
</html>
"""


# ---------------------------------------------------------------- homepage parts

def kw_attr(kws):
    """data-kw for the keyword highlighting in About (empty: fades for every keyword)."""
    return f' data-kw="{html.escape(" ".join(kws or []))}"'


def check_keywords(cv, page_html):
    """Every kw slug in cv.yml must be one of the keyword buttons in index.html."""
    known = set(re.findall(r'class="key"[^>]*data-kw="([a-z-]+)"', page_html))
    used = set()

    def walk(node):
        if isinstance(node, dict):
            for k, v in node.items():
                if k == "kw":
                    used.update(v or [])
                elif k == "topic_kw":
                    for kws in v.values():
                        used.update(kws or [])
                else:
                    walk(v)
        elif isinstance(node, list):
            for x in node:
                walk(x)
    walk(cv)
    unknown = sorted(used - known)
    if unknown:
        sys.exit(f"cv.yml uses keyword tags with no button in index.html: {', '.join(unknown)}")


def home_talks(items):
    """The homepage Talks list, in its own markup (a year on every row)."""
    rows = []
    for t in items:
        co = f'<span class="co">with {inline(t["with"], ".")}</span>' if t.get("with") else ""
        sl = f'<span class="slides">{slide_links(t, ".")}</span>' if t.get("slides") else ""
        rows.append(f'        <div class="talk"{kw_attr(t.get("kw"))}><div class="yr">{html.escape(str(t.get("when", "")))}</div>'
                    f'<div class="tt"><span class="ev">{inline(t["event"], ".")}</span>'
                    f'<em>{inline(t["title"], ".")}</em>{co}{sl}</div>'
                    f'<div class="vn">{inline(t.get("where", ""), ".")}</div></div>')
    return "\n".join(rows) + "\n"


def home_rows(items):
    out = []
    for i in items:
        body = f'<div class="what">{inline(i["what"], ".")}</div>'
        if i.get("detail"):
            body += f'<div class="where">{inline(i["detail"], ".")}</div>'
        if i.get("where"):
            body += f'<div class="where">{inline(i["where"], ".")}</div>'
        if i.get("notes"):
            body += '<ul class="notes">' + "".join(f"<li>{inline(n, '.')}</li>" for n in i["notes"]) + "</ul>"
        out.append(f'          <div class="cvs-row"><div class="when">{html.escape(dates(i.get("when")))}</div><div>{body}</div></div>')
    return out


def home_summary(cv):
    """The short CV in section 07: columns of sections, as listed under homepage: in cv.yml."""
    by_id = {s["id"]: s for s in cv["sections"]}
    cols = []
    for col in cv["homepage"]["summary_columns"]:
        parts = []
        for entry in col:
            if isinstance(entry, dict):  # one group of a section, optionally retitled
                group = next(g for g in by_id[entry["section"]]["groups"] if g["title"] == entry["group"])
                blocks = [(entry.get("title", group["title"]), group)]
            else:
                sec = by_id[entry]
                blocks = [(sec["title"], sec)] if sec.get("items") else [(g["title"], g) for g in sec.get("groups", [])]
            for title, node in blocks:
                parts.append(f"          <h3>{inline(title, '.')}</h3>")
                if node.get("layout") == "inline":
                    lis = "".join(f"<li>{inline(i['what'], '.')}</li>" for i in node["items"])
                    parts.append(f'          <ul class="cvs-list">{lis}</ul>')
                else:
                    parts.extend(home_rows(node["items"]))
        cols.append('        <div>\n' + "\n".join(parts) + '\n        </div>')
    return '      <div class="cvs">\n' + "\n".join(cols) + '\n      </div>\n'


LINK_ICON = ('<svg class="lk" viewBox="0 0 24 24" width="15" height="15" aria-hidden="true">'
             '<path d="M10 13a5 5 0 0 0 7 0l3-3a5 5 0 0 0-7-7l-1 1"/>'
             '<path d="M14 11a5 5 0 0 0-7 0l-3 3a5 5 0 0 0 7 7l1-1"/></svg>')


def find_group(node, title):
    """The group with this title anywhere under node (a section or group)."""
    for g in node.get("groups", []):
        if g.get("title") == title:
            return g
        hit = find_group(g, title)
        if hit:
            return hit
    return None


def count_theses(cv):
    """Replace {theses:AT} in the teaching section with the number of named theses at AT."""
    teaching = next(s for s in cv["sections"] if s["id"] == "teaching")

    def walk(node):
        for g in node.get("groups", []):
            for item in g.get("items", []):
                for at in re.findall(r"\{theses:([^}]+)\}", str(item.get("what", ""))):
                    n = sum(1 for t in g.get("theses", []) if t.get("at") == at)
                    item["what"] = item["what"].replace("{theses:%s}" % at, str(n))
            walk(g)
    walk(teaching)


def home_teaching(cv):
    """Section 03: institutions, summer-school cards and supervision, as mapped under homepage: teaching."""
    conf = cv["homepage"]["teaching"]
    teaching = next(s for s in cv["sections"] if s["id"] == "teaching")
    out = []
    for inst in conf["institutions"]:
        cols = []
        for col in inst["columns"]:
            if col.get("topics"):
                item = next(i for i in find_group(teaching, inst["name"])["items"] if i["what"] == col["topics"])
                entries = [(n, item.get("topic_kw", {}).get(n)) for n in item["topics"]]
            else:
                entries = [(i["what"], i.get("kw")) for src in col["from"] for i in find_group(teaching, src)["items"]
                           if not i.get("topics") and col["level"].lower() in str(i.get("detail", "")).lower()]
            lis = "".join(f"<li{kw_attr(k)}>{inline(n, '.')}</li>" for n, k in entries)
            cols.append(f'          <div class="level"><h4>{html.escape(col["title"])}</h4><ul>{lis}</ul></div>')
        out.append('      <div class="teach-inst">\n'
                   f'        <div class="inst"><h3>{html.escape(inst["name"])}</h3><span>{html.escape(inst["role"])}</span></div>\n'
                   '        <div class="levels">\n' + "\n".join(cols) + '\n        </div>\n      </div>\n')
    for item in find_group(teaching, conf["features"])["items"]:
        m = re.match(r"\[([^\]]+)\]\(([^)\s]+)\)(?:,\s*with\s+(.+))?$", item["what"])
        if m:
            title = (f'<a class="feat-link" href="{m.group(2)}" target="_blank" rel="noopener">'
                     f'{inline(m.group(1), ".")} {LINK_ICON}</a>')
            co = m.group(3)
        else:
            title, co = inline(item["what"], "."), None
        meta = [inline(item["detail"], ".")] if item.get("detail") else []
        meta.append(html.escape(" ".join(x for x in (item.get("where"), str(item.get("when", ""))) if x)))
        if co:
            meta.append("with " + inline(co, "."))
        out.append(f'      <div class="feature"{kw_attr(item.get("kw"))}>\n'
                   f'        <span class="ftag">Summer school · {html.escape(item["tag"])}</span>\n'
                   f'        <h3>{title}</h3>\n'
                   f'        <div class="meta">{" · ".join(meta)}</div>\n'
                   f'        <p>{inline(item["blurb"], ".")}</p>\n'
                   '      </div>\n')
    sup = find_group(teaching, conf["supervision"])
    rows = [f'        <div class="row"{kw_attr(t.get("kw"))}><div><span class="who">{html.escape(t["who"])}:</span> '
            f'<span class="ti">{inline(t["title"], ".")}</span></div>'
            f'<span class="deg">{html.escape(t["degree"])} · {html.escape(t["at"])} · {html.escape(str(t["year"]))}</span></div>'
            for t in sup["theses"]]
    out.append('      <div class="sup">\n        <h3>Supervision</h3>\n' + "\n".join(rows) + '\n      </div>\n')
    return "".join(out)


def fill(page_html, name, content):
    """Replace what sits between the <!-- cv:NAME start ... --> and <!-- cv:NAME end --> markers."""
    pat = re.compile(r"(<!-- cv:%s start[^>]*-->\n)(.*?)(<!-- cv:%s end -->)" % (name, name), re.S)
    if not pat.search(page_html):
        sys.exit(f"index.html has no cv:{name} markers; see cv/build.py")
    return pat.sub(lambda m: m.group(1) + content + m.group(3), page_html, count=1)


def update_homepage(cv):
    by_id = {s["id"]: s for s in cv["sections"]}
    page_html = HOME.read_text(encoding="utf-8")
    check_keywords(cv, page_html)
    page_html = fill(page_html, "teaching", home_teaching(cv))
    page_html = fill(page_html, "talks", home_talks(by_id[cv["homepage"]["talks"]]["items"][:cv["homepage"].get("talks_shown")]))
    page_html = fill(page_html, "summary", home_summary(cv))
    HOME.write_text(page_html, encoding="utf-8")


# ---------------------------------------------------------------- pdf

def print_pdf(page_html, cv):
    from playwright.sync_api import sync_playwright
    # Relative links resolve against the live site inside the PDF.
    printable = page_html.replace("<head>", f'<head>\n<base href="{SITE}/cv/">', 1)
    # In the PDF, Source Sans comes from Adobe's static fonts, which Chrome embeds as TrueType
    # (it embeds the variable font the web page uses as Type 3, which some viewers draw poorly).
    faces = "".join(
        f'@font-face{{font-family:"Source Sans 3 Print";font-style:{st};font-weight:{wt};'
        f'src:url({SITE}/fonts/SourceSans3-{nm}.ttf.woff2) format("woff2")}}'
        for nm, wt, st in (("Light", 300, "normal"), ("LightIt", 300, "italic"), ("Regular", 400, "normal"),
                           ("It", 400, "italic"), ("Semibold", 600, "normal"), ("SemiboldIt", 600, "italic"),
                           ("Bold", 700, "normal")))
    # Footer as in the old LaTeX CV: date | name · Curriculum Vitae | page, in small capitals.
    # Chrome draws @page margin boxes with the page's fonts but without OpenType small caps,
    # so the footer is set in smaller, spaced capitals instead.
    box = ('font-family:"Source Sans 3 Print";font-size:6.6pt;letter-spacing:.06em;color:#000;'
           'vertical-align:top;padding-top:4.8mm')
    centre = f'{plain(cv["name"])}\\a0 \\a0 \\a0 ·\\a0 \\a0 \\a0 Curriculum Vitae'.upper()
    foot = (f'@page{{size:A4;margin:19mm 19mm 21mm;'
            f'@bottom-left{{content:"{plain(cv["updated"]).upper()}";{box}}}'
            f'@bottom-center{{content:"{centre}";{box}}}'
            f'@bottom-right{{content:counter(page);text-align:right;{box};font-size:7pt;letter-spacing:0}}}}')
    printable = printable.replace("</head>", f'<style>{faces}:root{{--sans:"Source Sans 3 Print",sans-serif}}{foot}</style>\n</head>', 1)
    with tempfile.TemporaryDirectory() as tmp:
        src = pathlib.Path(tmp) / "cv.html"
        src.write_text(printable, encoding="utf-8")
        with sync_playwright() as p:
            chrome = os.environ.get("CHROME")
            browser = p.chromium.launch(executable_path=chrome) if chrome else p.chromium.launch()
            pg = browser.new_page()
            # The page's links point at the live site; serve its fonts from this repo, so the
            # PDF never depends on what is deployed.
            types = {".css": "text/css", ".woff2": "font/woff2"}

            def local(route):
                path = ROOT / route.request.url[len(SITE) + 1:].split("?")[0]
                if path.is_file():
                    route.fulfill(body=path.read_bytes(), headers={
                        "Content-Type": types.get(path.suffix, "application/octet-stream"),
                        "Access-Control-Allow-Origin": "*"})
                else:
                    route.abort()
            pg.route(SITE + "/fonts/**", local)
            pg.goto(src.as_uri(), wait_until="networkidle")
            pg.evaluate("document.fonts.ready")
            pg.pdf(path=str(OUT_PDF), print_background=True, prefer_css_page_size=True)
            browser.close()


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--no-pdf", action="store_true", help="write the page only")
    args = ap.parse_args()
    cv = yaml.safe_load(SRC.read_text(encoding="utf-8"))
    count_theses(cv)
    out = page(cv)
    OUT_HTML.write_text(out, encoding="utf-8")
    print(f"wrote {OUT_HTML.relative_to(ROOT)}")
    update_homepage(cv)
    print(f"updated {HOME.relative_to(ROOT)} (Teaching, Talks list, short CV)")
    if not args.no_pdf:
        print_pdf(out, cv)
        print(f"wrote {OUT_PDF.relative_to(ROOT)}")


if __name__ == "__main__":
    sys.exit(main())
