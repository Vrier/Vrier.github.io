#!/usr/bin/env python3
"""Fetches the page behind /recipes/make/: give it a link, get the recipe back as JSON.

A page in the browser may not read other sites, so this small server does it. It runs beside
Caddy on 127.0.0.1:8095 (see recipe-fetch.service) and needs only Python's standard library.

    GET /recipes/make/api?url=https://...
    -> {"name", "serves", "time", "ingredients": [...], "steps": [{"section", "text"}], "source"}
    -> {"error": "..."}

It hands back the recipe and never the page, so it is no use as a proxy. It connects only to
public addresses, and to the very address it has checked, so a link cannot reach what else
runs on this server. Nothing is written to disk or logged.
"""
import collections, html, http.client, ipaddress, json, re, socket, ssl, threading, time, zlib
from html.parser import HTMLParser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urljoin, urlsplit, quote

HOST, PORT = "127.0.0.1", 8095
AGENT = "Mozilla/5.0 (compatible; RecipeTables/1.0; +https://www.tstephen.com/recipes/make/)"
MAX_BYTES, SECONDS, REDIRECTS = 6_000_000, 15, 5
PER_VISITOR, PER_ALL, WINDOW = 20, 200, 600      # requests in ten minutes
KEEP, KEEP_FOR = 200, 3600                       # recipes remembered, and for how long


class Problem(Exception):
    """Something to tell the visitor."""


# ---- fetching ---------------------------------------------------------------

def public_address(host):
    try:
        found = socket.getaddrinfo(host, None, socket.AF_INET, socket.SOCK_STREAM)
    except (OSError, UnicodeError):
        raise Problem("There is no site at that address.")
    ips = [ipaddress.ip_address(f[4][0]) for f in found]
    if not ips or any(not ip.is_global or ip.is_multicast for ip in ips):
        raise Problem("That address is not a public website.")
    return str(ips[0])


class Pinned(http.client.HTTPConnection):
    """A connection to the address that was checked, whatever the name says a moment later."""
    def __init__(self, host, port, ip, tls, timeout):
        super().__init__(host, port, timeout=timeout)
        self.ip, self.tls = ip, tls

    def connect(self):
        self.sock = socket.create_connection((self.ip, self.port), self.timeout)
        if self.tls:
            self.sock = ssl.create_default_context().wrap_socket(self.sock, server_hostname=self.host)


def get(url):
    """The page at url, as text, and the address it ended up at."""
    deadline = time.monotonic() + SECONDS
    for _ in range(REDIRECTS + 1):
        try:
            u = urlsplit(url)
            host, port = u.hostname, u.port
        except ValueError:
            raise Problem("That does not look like a link.")
        if u.scheme not in ("http", "https") or not host or u.username or port not in (None, 80, 443):
            raise Problem("That does not look like a link to a web page.")
        tls = u.scheme == "https"
        c = Pinned(host, port or (443 if tls else 80), public_address(host), tls, max(1, deadline - time.monotonic()))
        try:
            path = quote(u.path or "/", safe="/%:@!$&'()*+,;=~-._") + ("?" + quote(u.query, safe="/%:@!$&'()*+,;=~-._?") if u.query else "")
            c.request("GET", path, headers={"User-Agent": AGENT, "Accept": "text/html,application/xhtml+xml", "Accept-Language": "en", "Accept-Encoding": "gzip"})
            r = c.getresponse()
            if r.status in (301, 302, 303, 307, 308) and r.headers.get("Location"):
                url = urljoin(url, r.headers["Location"])
                continue
            if r.status in (401, 402, 403, 429, 503):
                raise Problem("That site blocks this. Paste the recipe instead.")
            if r.status != 200:
                raise Problem(f"That page did not load (error {r.status}).")
            body = b""
            while chunk := r.read1(65536):
                body += chunk
                if len(body) > MAX_BYTES or time.monotonic() > deadline:
                    raise Problem("That page is too slow. Paste the recipe instead.")
            if r.headers.get("Content-Encoding", "").lower() == "gzip":
                body = zlib.decompressobj(31).decompress(body, MAX_BYTES)
            charset = r.headers.get_content_charset() or (re.search(rb'charset=["\']?([\w-]+)', body[:3000]) or [0, b"utf-8"])[1].decode()
            try:
                return body.decode(charset, "replace"), url
            except LookupError:
                return body.decode("utf-8", "replace"), url
        except (OSError, http.client.HTTPException, zlib.error):
            raise Problem("That page did not load. Paste the recipe instead.")
        finally:
            c.close()
    raise Problem("That link goes round in circles.")


# ---- reading ----------------------------------------------------------------

def plain(x):
    """Text without tags or entities (some sites escape them twice)."""
    x = html.unescape(html.unescape(str(x or "")))
    x = re.sub(r"<(?:br|/p|/li|/div)\b[^>]*>", "\n", x, flags=re.I)
    x = re.sub(r"<[^>]{0,500}>", "", x)
    return re.sub(r"\s*\n\s*", "\n", re.sub(r"[^\S\n]+", " ", x)).strip()


def listed(x):
    return x if isinstance(x, list) else [] if x is None else [x]


def recipes_in(x, depth=0):
    """Every schema.org Recipe inside a piece of JSON-LD."""
    if depth > 12:
        return
    if isinstance(x, list):
        for y in x:
            yield from recipes_in(y, depth + 1)
    elif isinstance(x, dict):
        if any(str(t).split("/")[-1].lower() == "recipe" for t in listed(x.get("@type"))):
            yield x
        for y in x.values():
            if isinstance(y, (list, dict)):
                yield from recipes_in(y, depth + 1)


def steps_in(x, section="", depth=0):
    if depth > 8:
        return
    if isinstance(x, str):
        for line in plain(x).split("\n"):
            if line:
                yield {"section": section, "text": line}
    elif isinstance(x, list):
        for y in x:
            yield from steps_in(y, section, depth + 1)
    elif isinstance(x, dict):
        inside = x.get("itemListElement") or x.get("steps")
        if inside and not x.get("text"):
            named = plain(x.get("name")) if "HowToSection" in listed(x.get("@type")) else ""
            yield from steps_in(inside, named or section, depth + 1)
        else:
            yield from steps_in(x.get("text") or x.get("description") or x.get("name") or "", section, depth + 1)


def duration(iso):
    m = re.fullmatch(r"P(?:(\d+)D)?(?:T(?:(\d+)H)?(?:(\d+)M)?(?:[\d.]+S)?)?", str(iso or "").strip().upper())
    if not m:
        return ""
    minutes = int(m[1] or 0) * 1440 + int(m[2] or 0) * 60 + int(m[3] or 0)
    h, mins = divmod(minutes, 60)
    return " ".join(([f"{h} hr"] if h else []) + ([f"{mins} min"] if mins else []))


def servings(x):
    options = [plain(y) for y in listed(x) if plain(y)]
    best = re.sub(r"(\d)\.0\b", r"\1", max(options, key=len, default=""))[:60]
    if m := re.fullmatch(r"(\d+) (\d.*)", best):       # "4 1.25 cups each"
        best = f"Serves {m[1]} ({m[2]})"
    return f"Serves {best}" if re.fullmatch(r"\d+(?:\s?[-–]\s?\d+)?", best) else best


class Page(HTMLParser):
    """Collects the JSON-LD, and the older itemprop markup for pages without it."""
    VOID = set("area base br col embed hr img input link meta source track wbr".split())
    PROPS = {"recipeingredient": "ingredients", "ingredients": "ingredients", "recipeinstructions": "steps"}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.ld, self.script, self.title, self.in_title = [], None, "", False
        self.props, self.open, self.depth = {"ingredients": [], "steps": []}, None, 0

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "script":
            self.script = [] if "ld+json" in (a.get("type") or "") else None
        elif tag == "title":
            self.in_title = not self.title
        if self.open:
            if tag in ("br", "li", "p"):
                self.open[1].append("\n")
            self.depth += tag not in self.VOID
        elif tag not in self.VOID and (kind := self.PROPS.get((a.get("itemprop") or "").lower())):
            self.open, self.depth = (kind, []), 1

    def handle_endtag(self, tag):
        if tag == "script" and self.script is not None:
            self.ld.append("".join(self.script)); self.script = None
        self.in_title = False
        if self.open and tag not in self.VOID:
            self.depth -= 1
            if self.depth <= 0:
                self.props[self.open[0]].append("".join(self.open[1])); self.open = None

    def handle_data(self, data):
        if self.script is not None:
            self.script.append(data)
        elif self.in_title:
            self.title += data
        elif self.open:
            self.open[1].append(data)


def read(page, source):
    p = Page()
    p.feed(page); p.close()
    found = []
    for block in p.ld:
        try:
            found += recipes_in(json.loads(re.sub(r"^\s*(?:<!--|//<!\[CDATA\[)|(?:-->|//\]\]>)\s*$", "", block).strip().rstrip(";"), strict=False))
        except (ValueError, RecursionError):
            pass
    best = {"ingredients": [], "steps": []}
    for r in found:
        got = {"name": re.sub(r"\s+recipe$", "", plain(r.get("name") or r.get("headline")).replace("\n", " "), flags=re.I)[:120], "serves": servings(r.get("recipeYield") or r.get("yield")),
               "time": duration(r.get("totalTime")) or duration(r.get("cookTime")),
               "ingredients": [plain(x).replace("\n", " ") for x in listed(r.get("recipeIngredient") or r.get("ingredients")) if isinstance(x, str) and plain(x)],
               "steps": list(steps_in(r.get("recipeInstructions")))}
        if (bool(got["steps"]), len(got["ingredients"])) > (bool(best["steps"]), len(best["ingredients"])):
            best = got
    if not (best["ingredients"] and best["steps"]) and p.props["ingredients"] and p.props["steps"]:
        best = {"name": plain(re.split(r" [|–—-] ", p.title)[0])[:120], "serves": "", "time": "",
                "ingredients": [re.sub(r"\s+", " ", x).strip() for x in p.props["ingredients"] if x.strip()],
                "steps": [{"section": "", "text": t} for x in p.props["steps"] if (t := re.sub(r"\s+", " ", x).strip())] if len(p.props["steps"]) > 1
                         else list(steps_in(p.props["steps"][0]))}
    if not (best["ingredients"] and best["steps"]):
        raise Problem("No recipe found there. Paste it instead.")
    best["ingredients"], best["steps"] = [x[:300] for x in best["ingredients"][:80]], [{**s, "text": s["text"][:3000]} for s in best["steps"][:80]]
    return {**best, "source": source}


# ---- serving ----------------------------------------------------------------

lock, asked, kept, busy = threading.Lock(), collections.defaultdict(collections.deque), collections.OrderedDict(), threading.BoundedSemaphore(8)


def allowed(visitor):
    now = time.monotonic()
    with lock:
        for who in [w for w, q in asked.items() if q[-1] < now - WINDOW]:
            del asked[who]
        for who, limit in ((visitor, PER_VISITOR), ("everyone", PER_ALL)):
            q = asked[who]
            while q and q[0] < now - WINDOW:
                q.popleft()
            if len(q) >= limit:
                return False
            q.append(now)
    return True


def recipe(url):
    with lock:
        if url in kept and kept[url][0] > time.monotonic() - KEEP_FOR:
            return kept[url][1]
    if not busy.acquire(blocking=False):
        raise Problem("Too many recipes at once. Try again in a moment.")
    try:
        got = read(*get(url))
    finally:
        busy.release()
    with lock:
        kept[url] = (time.monotonic(), got)
        while len(kept) > KEEP:
            kept.popitem(last=False)
    return got


class Handler(BaseHTTPRequestHandler):
    timeout = 20

    def do_GET(self):
        u = urlsplit(self.path)
        url = parse_qs(u.query).get("url", [""])[0].strip()[:2000]
        if u.path != "/recipes/make/api":
            return self.reply(404, {"error": "Not here."})
        if url and "://" not in url:
            url = "https://" + url
        visitor = self.headers.get("X-Forwarded-For", "").split(",")[-1].strip() or self.client_address[0]
        try:
            if not url:
                raise Problem("Give a link to a recipe.")
            if not allowed(visitor):
                return self.reply(429, {"error": "That is a lot of recipes. Try again in ten minutes."})
            self.reply(200, recipe(url))
        except Problem as e:
            self.reply(422, {"error": str(e)})
        except Exception:
            self.reply(500, {"error": "That did not work. Paste the recipe instead."})

    def reply(self, status, data):
        body = json.dumps(data, ensure_ascii=False).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("X-Robots-Tag", "noindex")
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *_):
        pass


if __name__ == "__main__":
    ThreadingHTTPServer((HOST, PORT), Handler).serve_forever()
