set -e
starter=examples/starter/mathlib.toml
sub=$W/fresh/subset.toml
date -u
time lake -f "$starter" --wfail lean examples/starter/GeometryStarter.lean -- -DautoImplicit=false -DwarningAsError=true
date -u
time lake -f "$starter" exe mathlib/cache --cache-from=master get $(cat $W/fresh/mathlibs) >$W/logs/mathget 2>&1
date -u
df -h /dev/shm .
lake -f "$sub" env printenv LEAN_PATH >$W/fresh/leanpath
time lake -f "$sub" build --wfail +LeanGeometryTests.FixedTimeSlice +LeanGeometryTests.TangentPlane +LeanGeometryTests.HalfPlaneTangent +TauCeti.Geometry.MeasureTheory.Rectifiable.Basic
date -u
git diff --exit-code
