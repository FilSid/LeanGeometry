#!/bin/bash
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
cd "${LG_REPO:-/workspace/LeanGeometry}"
expected="${1:?supply the reviewed Git revision}"
test "$(git rev-parse HEAD)" = "$expected"
test -z "$(git status --porcelain --untracked-files=all)"
echo "Initial library review at 70cde24f2620bbc169cbec83bab87d159147cfd9"
echo "Checking revision $expected"
git diff --stat 70cde24f2620bbc169cbec83bab87d159147cfd9 "$expected"
bash "$d/clients.sh"
test "$(git rev-parse HEAD)" = "$expected"
test -z "$(git status --porcelain --untracked-files=all)"
echo "Independent client replay passed at $expected"
