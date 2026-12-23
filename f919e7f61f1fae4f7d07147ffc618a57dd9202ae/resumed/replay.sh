#!/usr/bin/env bash
# From the already built project root, run bash /path/to/resumed/replay.sh /path/to/handoff.
set -euo pipefail
export LC_ALL=C
r=$(cd "$(dirname "$0")" && pwd)
h=$(cd "${1:-$r/../handoff}" && pwd)
rev=f919e7f61f1fae4f7d07147ffc618a57dd9202ae
manifest=4b4edf0165c9412366f7e26c053e1160e2b0d9f06ac6afa7ed5ebe9e809b6f9d
test_file=test/LeanGeometryTests/BrakkeMultiplicity.lean
classification="$h/$rev/clients/Classification.lean.inc"
client="$r/ThreeHalves.lean.inc"
trap 'rc=$?; date -u --iso-8601=seconds; echo "exit=$rc"' EXIT
date -u --iso-8601=seconds
pwd
git rev-parse HEAD
test "$(git rev-parse HEAD)" = "$rev"
test -z "$(git status --porcelain --untracked-files=normal)"
(
  cd "$h"
  printf '%s  SHA256SUMS\n' "$manifest" | sha256sum -c -
  sha256sum -c --quiet SHA256SUMS
  echo "Verified $(wc -l < SHA256SUMS) handoff files against $manifest"
)
sha256sum "$test_file" "$classification" "$client" "$r/replay.sh"
lake env lean --version
echo 'cat BrakkeMultiplicity.lean Classification.lean.inc ThreeHalves.lean.inc | lake env lean -DautoImplicit=false -DwarningAsError=true --stdin'
cat "$test_file" "$classification" "$client" | lake env lean -DautoImplicit=false -DwarningAsError=true --stdin
test -z "$(git status --porcelain --untracked-files=normal)"
echo 'git status clean before and after replay'
