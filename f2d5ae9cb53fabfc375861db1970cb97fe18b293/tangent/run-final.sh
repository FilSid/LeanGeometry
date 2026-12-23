#!/usr/bin/env bash
set -euo pipefail
out="$(dirname "$(realpath "$0")")"
cd /workspace/LeanGeometry
old=0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b
rev=f2d5ae9cb53fabfc375861db1970cb97fe18b293
verify_revision() {
  echo "workspace HEAD $(git rev-parse HEAD)"
  test "$(git rev-parse HEAD)" = "$rev"
  test -z "$(git status --porcelain --untracked-files=all)"
  echo 'Clean tracked and untracked status.'
}
verify_revision
echo "Initial review $old"
git diff --stat "$old" "$rev"
git diff --exit-code "$old" "$rev" -- LeanGeometry LeanGeometry.lean compat lean-toolchain lakefile.toml lake-manifest.json docs/acceptance.md test/LeanGeometryTests/{TangentPlane,TangentConeCompat,HalfPlaneTangent}.lean
echo 'Library, compat, pins, acceptance instructions and the three original tests unchanged.'
git log -1 --format='%H %aN %s' "$rev" -- LeanGeometry/GMT/Rectifiable/TangentPlane.lean
git ls-tree "$rev" -- LeanGeometry/GMT/Rectifiable/TangentPlane.lean test/LeanGeometryTests/PlaneVarifold.lean
sha256sum "$out"/{expected.md,rectifiability.tex,client.lean,edge.lean,probe.lean}
export LEAN_PATH="$(cat "$out/../leanpath")"
export LEAN_NUM_THREADS=1
lean --version
echo "LEAN_PATH=$LEAN_PATH"
echo "LEAN_NUM_THREADS=$LEAN_NUM_THREADS"
for src in "$out"/{client,edge,probe}.lean LeanGeometry/GMT/Rectifiable/TangentPlane.lean test/LeanGeometryTests/{TangentPlane,TangentConeCompat,HalfPlaneTangent,PlaneVarifold}.lean; do
  echo "lean -DwarningAsError=true -DautoImplicit=false --stdin < $src"
  lean -DwarningAsError=true -DautoImplicit=false --stdin < "$src"
  echo 'exit 0'
done
verify_revision
echo 'All eight focused checks passed.'
