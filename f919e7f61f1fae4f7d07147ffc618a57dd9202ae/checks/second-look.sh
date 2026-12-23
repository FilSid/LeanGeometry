# From the restored checkout, give the path of the extracted revision directory.
set -euo pipefail
r=$(realpath "$1")
sha=$(cat "$r/final-head")
test "$(git rev-parse HEAD)" = "$sha"
test -z "$(git status --porcelain)"
tmp=$(mktemp -d)
cp -R "$r"/{integral,bridge,time} "$tmp"
export LG_REPO="$PWD" LG_ROOT="$PWD"
unset LEAN_PATH
LG_LEAN_PATH=$(lake env printenv LEAN_PATH)
export LG_LEAN_PATH LEAN_PATH="$LG_LEAN_PATH"
echo "$sha"
bash "$tmp/integral/replay.sh" "$sha"
bash "$tmp/bridge/replay.sh"
bash "$tmp/time/check.sh" Basic Integral Stationary MassDrop Plane Test
bash "$tmp/time/check-extra.sh"
test "$(git rev-parse HEAD)" = "$sha"
test -z "$(git status --porcelain)"
echo 'Independent D/E clients replayed'
