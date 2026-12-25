#!/usr/bin/env bash
# Sets up the link reader for /recipes/make/ on the server. Run as root, once, after this
# folder is live and the Caddyfile in Vrier/compose has its line for /recipes/make/api:
#
#   bash /srv/www/recipes/make/install.sh
#
# Safe to run again.
set -euo pipefail
[ "$(id -u)" -eq 0 ] || { echo "Run this as root."; exit 1; }
here=/srv/www/recipes/make
install -m 644 "$here/recipe-fetch.service" /etc/systemd/system/recipe-fetch.service
systemctl daemon-reload
systemctl enable -q recipe-fetch
systemctl restart recipe-fetch
sleep 2
api='127.0.0.1:8095/recipes/make/api?url='
echo "== The link reader"
curl -s "http://${api}" | grep -q 'Give a link' && echo "   running" || { echo "   NOT running:"; journalctl -u recipe-fetch -n 20 --no-pager; exit 1; }
curl -s "http://${api}http://127.0.0.1/" | grep -q 'not a public website' && echo "   refuses addresses on this server" || { echo "   does NOT refuse private addresses; stopping it."; systemctl disable --now recipe-fetch; exit 1; }
echo "== Through Caddy"
curl -s 'https://www.tstephen.com/recipes/make/api?url=' | grep -q 'Give a link' && echo "   working" || echo "   not yet: run caddy-apply.sh, once the Caddyfile change is on main."
