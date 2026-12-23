#!/bin/bash
set -euo pipefail
here=/workspace/P6-BC/blowup
cd /workspace/LeanGeometry
base=264de5e3c42f1ccb393d8792227fb0087e05295c
expected=$1
test "$(git rev-parse HEAD)" = "$expected"
test -z "$(git status --porcelain)"
git diff --name-status "$base" "$expected"
git diff --exit-code "$base" "$expected" -- LeanGeometry/GMT/Rectifiable LeanGeometry/GMT/Density LeanGeometry/Compat/Rectifiable/Cone.lean LeanGeometry/Compat/Varifold/Integral.lean LeanGeometry/GMT/Varifold/Integral.lean lean-toolchain lakefile.toml lake-manifest.json compat/openga/ docs/upstreams.json
git diff "$base" "$expected" -- test/LeanGeometryTests/TangentConeCompat.lean test/LeanGeometryTests/HalfPlaneTangent.lean
bash "$here/all.sh"
sha256sum "$here/apex.lean" "$here/final.sh"
bash "$here/run.sh" apex
export LEAN_PATH="$(cat /workspace/P6-BC/leanpath)"
export LEAN_NUM_THREADS=1
for f in test/LeanGeometryTests/TangentConeCompat.lean test/LeanGeometryTests/HalfPlaneTangent.lean; do
  echo "lean -DautoImplicit=false -DwarningAsError=true $f"
  lean -DautoImplicit=false -DwarningAsError=true "$f"
  echo "$f exit 0"
done
test "$(git rev-parse HEAD)" = "$expected"
test -z "$(git status --porcelain)"
echo "$expected final recheck passed"
