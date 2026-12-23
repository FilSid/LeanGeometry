#!/usr/bin/env bash
# Run against the isolated Lean environment prepared for this experiment.
set -eo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
base=$(dirname "$here")
cd "$base/code"
source "$base/fresh/env"
export LEAN_PATH="$(cat "$base/fresh/leanpath")"
set -u
flags=(-DautoImplicit=false -DwarningAsError=true)
client="$here/SliceRectifiability.lean"
baseline=test/LeanGeometryTests/FixedTimeSlice.lean
date -u +%FT%TZ
git rev-parse HEAD
lean --version
sha256sum lean-toolchain lake-manifest.json "$baseline" "$client"
echo 'Replaying the original fixed-time slice'
lean "${flags[@]}" "$baseline"
date -u +%FT%TZ
echo 'Checking the new client'
lean "${flags[@]}" "$client"
date -u +%FT%TZ
echo 'Printing types and axioms in a separate process'
{
  cat "$client"
  cat <<'LEAN'
open LeanGeometry.Huisken1990.SmoothMaterialCover
open LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow
#check exists_countable_lipschitz_slice_cover
#check exists_finite_lipschitz_cover
#check slice_carrier
#print axioms exists_mem_chart_ball
#print axioms exists_uniform_chart_radius
#print axioms exists_lipschitzOnWith_chart
#print axioms exists_countable_lipschitz_cover
#print axioms exists_finite_lipschitz_cover
#print axioms countablyRectifiable_range
#print axioms euclideanHausdorffMeasure_range_lt_top
#print axioms exists_countable_lipschitz_slice_cover
#print axioms slice_carrier
#print axioms slice_carrier_endpoints
#print axioms unit_sphere_carrier
LEAN
} | lean "${flags[@]}" --stdin
date -u +%FT%TZ
