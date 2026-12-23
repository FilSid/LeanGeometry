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
lake --no-ansi --no-cache build --wfail +LeanGeometry.Compat.Grassmannian.PaperLib \
  +LeanGeometry.Compat.Grassmannian.Surface \
  +LeanGeometry.Compat.Rectifiable.Cone \
  +LeanGeometry.Compat.Rectifiable.Surface \
  +LeanGeometry.Compat.Varifold.Basic \
  +LeanGeometry.Compat.Varifold.FirstVariation \
  +LeanGeometry.Compat.Varifold.Stationary \
  +LeanGeometry.GMT.Rectifiable.Density \
  +LeanGeometry.GMT.Rectifiable.HalfPlane \
  +LeanGeometryTests.RectifiableCompat \
  +LeanGeometryTests.GrassmannianCompat \
  +LeanGeometryTests.TangentConeCompat \
  +LeanGeometryTests.HalfPlaneTangent \
  +LeanGeometryTests.VarifoldVariation \
  +LeanGeometryTests.PlaneVarifold \
  +LeanGeometryTests.DensityCompat \
  +LeanGeometryTests.BrakkeCompat
for mod in LeanGeometry/Compat/Grassmannian/PaperLib LeanGeometry/Compat/Grassmannian/Surface LeanGeometry/Compat/Rectifiable/Cone LeanGeometry/Compat/Rectifiable/Surface LeanGeometry/Compat/Varifold/Basic LeanGeometry/Compat/Varifold/FirstVariation LeanGeometry/Compat/Varifold/Stationary LeanGeometry/GMT/Rectifiable/Density LeanGeometry/GMT/Rectifiable/HalfPlane LeanGeometryTests/RectifiableCompat LeanGeometryTests/GrassmannianCompat LeanGeometryTests/TangentConeCompat LeanGeometryTests/HalfPlaneTangent LeanGeometryTests/VarifoldVariation LeanGeometryTests/PlaneVarifold LeanGeometryTests/DensityCompat LeanGeometryTests/BrakkeCompat; do
  for suffix in olean olean.private olean.server; do
    obj=".lake/build/lib/lean/$mod.$suffix"
    cmp "$obj" "$root/$obj"
    sha256sum "$obj"
  done
done
