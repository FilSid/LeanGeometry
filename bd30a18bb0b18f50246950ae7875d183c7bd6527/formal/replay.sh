#!/bin/bash
# From a clean trusted source checkout with the reviewed build available.
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
test "$(git rev-parse HEAD)" = bd30a18bb0b18f50246950ae7875d183c7bd6527
sha256sum -c "$d/logs/tracked.sha256"
base=2b22c85444be823e052204b37bd1d9298de13c69
args=(--base "$base" --report "$d/starter/starter-report.md" --log "$d/starter/starter.log")
for i in {1..27}; do args+=(--report "$d/certificates/$i.md"); done
while read -r n; do args+=(--expect "$n"); done < "$d/claims66.txt"
python3 -B scripts/check_contribution.py "${args[@]}" --replay
