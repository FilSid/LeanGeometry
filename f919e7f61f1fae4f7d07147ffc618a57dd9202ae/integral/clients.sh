#!/bin/bash
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
cd "${LG_REPO:-/workspace/LeanGeometry}"
export LEAN_PATH="${LG_LEAN_PATH:-$(cat "$d/../leanpath")}"
export LEAN_NUM_THREADS=1
lean --version
sha256sum lean-toolchain lakefile.toml lake-manifest.json LeanGeometry/GMT/Varifold/Integral.lean \
  LeanGeometry/Compat/Varifold/Plane.lean test/LeanGeometryTests/BrakkeMultiplicity.lean
{
  echo "import LeanGeometry.Compat.Varifold.Plane"
  tail -n +2 "$d/Integral.lean"
  cat "$d/WrongPlane.lean.in"
} | cmp - "$d/WrongPlane.lean"
for client in Integral.lean Plane.lean NullChange.lean WrongPlane.lean probe.txt plane-probe.txt; do
  echo "lean -DautoImplicit=false -DwarningAsError=true --stdin < $client"
  sha256sum "$d/$client"
  lean -DautoImplicit=false -DwarningAsError=true --stdin < "$d/$client"
  echo "success $client"
done
tf="test/LeanGeometryTests/BrakkeMultiplicity.lean"
echo "cat $tf Multiplicity.lean.in | lean -DautoImplicit=false -DwarningAsError=true --stdin"
sha256sum "$tf" "$d/Multiplicity.lean.in"
cat "$tf" "$d/Multiplicity.lean.in" | lean -DautoImplicit=false -DwarningAsError=true --stdin
echo "success $tf + Multiplicity.lean.in"
for tf in PlaneVarifold BrakkeCompat LocalBrakke BrakkePlane; do
  file="test/LeanGeometryTests/$tf.lean"
  echo "lean -DautoImplicit=false -DwarningAsError=true --stdin < $file"
  sha256sum "$file"
  lean -DautoImplicit=false -DwarningAsError=true --stdin < "$file"
  echo "success $file"
done
echo "All independent client checks completed."
