#!/usr/bin/env python3
"""Makes mini.json, the small list that the game on the homepage (mini.html) plays with.

    python3 -I whos-on-my-head/mini.py

It cuts players.json and questions.json down to the best-known players and the
questions that tell them apart. Run it again when either file changes; the
deploy (.github/workflows/deploy.yml) also does, so the live copy keeps up.
"""
import base64, json, re, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "mini.json"
SIZE = 500
# People think of these, and the rankings leave them out
ALSO = ["Paul Gascoigne", "Damien Duff", "George Best", "Bobby Charlton", "Alan Shearer", "Peter Crouch", "Robbie Keane", "Jack Charlton",
        "Shay Given", "Liam Brady", "Paul McGrath", "John O'Shea", "Séamus Coleman", "Kenny Dalglish", "Denis Law", "Ian Rush", "Ryan Giggs",
        "Matt Le Tissier", "Teddy Sheringham", "Gordon Banks", "Geoff Hurst", "Stanley Matthews", "Bryan Robson", "Glenn Hoddle", "Tony Adams",
        "David Seaman", "Sol Campbell", "Jamie Carragher", "Gary Neville", "Paul Scholes", "Ally McCoist", "Jay-Jay Okocha", "Michael Essien",
        "Cafu", "Alisson Becker", "Jan Oblak", "Robert Pires", "Emile Heskey", "Troy Deeney", "Evan Ferguson"]
NOT = {"Ahmed Ben Bella", "Boyko Borisov"}                                     # politicians who played a little

players = json.loads((HERE / "players.json").read_text())
questions = json.loads((HERE / "questions.json").read_text())

able = [i for i, p in enumerate(players) if p["score"] is not None and p["name"] not in NOT]    # without a score, never on anyone's head
def ranks(field):
    return {i: r for r, i in enumerate(sorted(able, key=lambda i: -(players[i][field] or 0)), 1)}
score, fame, views = ranks("score"), ranks("fame"), ranks("views")
# How well known: likely on the podcast, or both written about and read about. Readers alone would let in whoever was in the news that month.
known = {i: r for r, i in enumerate(sorted(able, key=lambda i: fame[i] * views[i]), 1)}
keep = sorted(able, key=lambda i: (min(score[i], known[i]), i))[:SIZE]
names = {}
for i in able:
    if players[i]["name"] not in names or players[i]["fame"] > players[names[players[i]["name"]]]["fame"]:
        names[players[i]["name"]] = i
for name in ALSO:
    if name not in names:
        print("not in players.json:", name, file=sys.stderr)
    elif names[name] not in keep:
        keep.append(names[name])
place = {i: k for k, i in enumerate(keep)}
b64 = lambda b: base64.b64encode(bytes(b)).decode()

out = []
for q in questions:
    if "plain" in q:                                                       # the ones written to be fun
        continue
    yes = base64.b64decode(q["yes"])
    has = [yes[i >> 3] >> (7 - (i & 7)) & 1 for i in keep]
    if not .01 * len(keep) <= sum(has) <= .99 * len(keep):                 # true of hardly anyone here, or of nearly everyone
        continue
    bits = bytearray(-(-len(keep) // 8))
    for k, h in enumerate(has):
        bits[k >> 3] |= h << (7 - (k & 7))
    new = {"text": re.sub(r" (in|from) (Netherlands|United|Czech|People's|Democratic)", r" \1 the \2", q["text"]), "yes": b64(bits)}
    if "chance" in q:
        chance = base64.b64decode(q["chance"])
        new["chance"] = b64(chance[i] for i in keep)
    some = [x for a, b in zip(q.get("some", [])[::2], q.get("some", [])[1::2]) if a in place for x in (place[a], b)]
    if some:
        new["some"] = some
    out.append(new)

OUT.write_text(json.dumps({"all": sum(p["score"] is not None for p in players), "players": [[players[i]["name"], round(players[i]["score"], 3)] for i in keep], "questions": out},
                          ensure_ascii=False, separators=(",", ":")) + "\n")
print(f"{len(keep)} players, {len(out)} questions, {OUT.stat().st_size // 1024} KB", file=sys.stderr)
