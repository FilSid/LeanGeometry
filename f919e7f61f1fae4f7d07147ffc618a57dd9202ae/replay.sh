# Run from a clean, trusted LeanGeometry checkout at the recorded revision.
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
test "$(git rev-parse HEAD)" = "$(cat "$d/final-head")"
sha256sum -c "$d/checks/locks.sha256"
args=(--base "$(cat "$d/base")" --report "$d/starter-report.md" --log "$d/starter.log")
for f in "$d"/certificates/*.md; do args+=(--report "$f"); done
while read -r n; do args+=(--expect "$n"); done < "$d/claims.txt"
python3 -B scripts/check_contribution.py "${args[@]}" --replay
