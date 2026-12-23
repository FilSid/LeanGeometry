#!/usr/bin/env bash
set -euo pipefail
out="$(dirname "$(realpath "$0")")"
cd /workspace/LeanGeometry
rev="$(git rev-parse "${1:-HEAD}")"
printf 'reviewed revision %s\n' "$rev"
verify_inputs() {
  echo "workspace HEAD $(git rev-parse HEAD)"
  git diff --exit-code "$rev" -- LeanGeometry LeanGeometry.lean compat lean-toolchain lakefile.toml lake-manifest.json test/LeanGeometryTests/{TangentPlane,TangentConeCompat,HalfPlaneTangent}.lean
  echo 'Library, pins and tested source files agree with reviewed revision'
}
verify_inputs
git log -1 --format='%H %an %s' "$rev" -- LeanGeometry/GMT/Rectifiable/TangentPlane.lean
git ls-tree "$rev" -- LeanGeometry/GMT/Rectifiable/TangentPlane.lean
sha256sum "$out"/{expected.md,rectifiability.tex,client.lean,edge.lean,probe.lean}
for src in "$out"/{client,edge,probe}.lean LeanGeometry/GMT/Rectifiable/TangentPlane.lean test/LeanGeometryTests/{TangentPlane,TangentConeCompat,HalfPlaneTangent}.lean; do
  echo "LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -DautoImplicit=false --stdin < $src"
  LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -DautoImplicit=false --stdin < "$src"
  echo 'exit 0'
done
verify_inputs
echo 'All scoped checks passed'
