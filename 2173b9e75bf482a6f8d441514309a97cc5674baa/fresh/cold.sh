set -euo pipefail
source /workspace/P62/fresh/env
export HOME=/tmp/empty TMPDIR=/tmp XDG_CACHE_HOME=/tmp/empty/.cache MATHLIB_CACHE_DIR=/tmp/empty/m LAKE_CACHE_DIR=/tmp/empty/l
mkdir -p "$HOME"
date -u
test ! -d /workspace/LeanGeometry
test ! -e /workspace/P6-DE
test ! -e /workspace/.lean-toolchains
test ! -e .lake/build
test ! -e .lake/packages/TauCeti/.lake/build
test ! -e compat/openga/.lake/build
ls -A /workspace
sha256sum lean-toolchain lake-manifest.json
time lake --no-cache -f examples/starter/mathlib.toml --wfail lean examples/starter/GeometryStarter.lean -- -DautoImplicit=false -DwarningAsError=true
time lake --no-cache -f "$W/fresh/subset.toml" build --wfail +LeanGeometryTests.FixedTimeSlice +LeanGeometryTests.TangentPlane +LeanGeometryTests.HalfPlaneTangent +TauCeti.Geometry.MeasureTheory.Rectifiable.Basic
date -u
bash $W/fresh/recovery.sh
sha256sum lean-toolchain lake-manifest.json
