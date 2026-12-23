# Trusted project checkout and external evidence directory containing this script.
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
test "$(git rev-parse HEAD)" = "$(cat "$d/final-head")"
args=(--base "$(cat "$d/start")")
for f in "$d"/certificates/*.md;do args+=(--report "$f");done
while read -r n;do args+=(--expect "$n");done < <(jq -r '.declarations[]' "$d"/reviews/*.json)
python3 -B scripts/check_contribution.py "${args[@]}" --replay
