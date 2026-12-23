# Run from the clean project with pinned external packages already prepared.
set -euo pipefail
root=$PWD
d=$(mktemp -d)
git rev-parse HEAD
git archive HEAD | tar -xC "$d"
mkdir "$d/.lake"
ln -s "$root/.lake/packages" "$d/.lake/packages"
cd "$d"
export LAKE_CACHE_DIR="$d/cache" LAKE_ARTIFACT_CACHE=false LEAN_NUM_THREADS=2
lean --version
test ! -d .lake/build && test ! -d compat/openga/.lake && test ! -d compat/qin/.lake
lake --no-ansi --no-cache build --wfail +LeanGeometry.GMT.Varifold.FirstVariation \
  +LeanGeometry.GMT.Density.Basic +LeanGeometry.GMT.Rectifiable.TangentPlane \
  +LeanGeometryTests.PlaneVarifold +LeanGeometryTests.VarifoldVariation \
  +LeanGeometryTests.TangentPlane +LeanGeometryTests.DensityCompat \
  +LeanGeometryTests.TangentConeCompat +LeanGeometryTests.FixedTimeSlice
for mod in Varifold/FirstVariation Density/Basic Rectifiable/TangentPlane; do
  for suffix in olean olean.private olean.server; do
    obj=".lake/build/lib/lean/LeanGeometry/GMT/$mod.$suffix"
    cmp "$obj" "$root/$obj"
    sha256sum "$obj"
  done
done
