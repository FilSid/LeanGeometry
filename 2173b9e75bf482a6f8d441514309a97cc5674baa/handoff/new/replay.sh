#!/usr/bin/env bash
set -eo pipefail
source /workspace/P62/fresh/env
export LEAN_PATH="$(cat "$W/fresh/leanpath")"
R="$W/handoff/receive"
D="$W/handoff/new"
F=test/LeanGeometryTests/FixedTimeSlice.lean
S="$R/SliceRectifiability.lean"
test "$(git rev-parse HEAD)" = f919e7f61f1fae4f7d07147ffc618a57dd9202ae
test "$(git -C "$R" rev-parse HEAD)" = 5add7ee93f56201e39d7fdb7827ec9896fe3961b
git diff --exit-code HEAD -- "$F" lean-toolchain lakefile.toml lake-manifest.json
git -C "$R" diff --exit-code HEAD -- SliceRectifiability.lean
lean --version
lean -DautoImplicit=false -DwarningAsError=true "$S"
{
  echo module
  grep -h '^import ' "$F" "$S" | sort -u
  for f in "$F" "$S"; do
    echo section
    sed '/^module$/d; /^import /d' "$f"
    echo end
  done
  cat "$D/AmbientSlicePlane.lean"
  echo '#print axioms LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.exists_ambient_slice_plane'
  echo '#print axioms LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.exists_ambient_slice_plane_at_endpoints'
} | lean -DautoImplicit=false -DwarningAsError=true --stdin
