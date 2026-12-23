set -eu
source /workspace/P62/fresh/env
export TMPDIR=/tmp
test ! -e /workspace/LeanGeometry && test ! -e /workspace/P6-DE && test ! -e /workspace/.lean-toolchains || exit 1
export LEAN_PATH="$(cat "$W/fresh/leanpath")"
date -u
check(){
  echo "check $1"
  lean -DautoImplicit=false -DwarningAsError=true "$1" >"$W/logs/${1##*/}.out" 2>&1 || { tail -c500 "$W/logs/${1##*/}.out"; return 1; }
}
check "$W/protocol/Target.lean"
for c in FixedTimeSlice TangentPlane HalfPlaneTangent; do check test/LeanGeometryTests/$c.lean; done
for n in 9 10 20 23; do
 check "$W/clients/Cert$n.lean"
 diff -u "$W/clients/Cert$n.out" "$W/logs/Cert$n.lean.out"
done
export LEAN_PATH="$W/code/.lake/mathlib-build/lib/lean:$LEAN_PATH"
check examples/starter/GeometryStarter.lean
date -u
