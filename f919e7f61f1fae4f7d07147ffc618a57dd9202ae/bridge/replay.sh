#!/usr/bin/env bash
# Run from the pinned LeanGeometry checkout with LEAN_PATH already set by Lake.
set -euo pipefail
B=$(cd "$(dirname "$0")" && pwd)
echo 'Review target f919e7f61f1fae4f7d07147ffc618a57dd9202ae'
lean --version
sha256sum lean-toolchain lake-manifest.json papers/GMT-stack/README.md \
  LeanGeometry/Compat/{Varifold/Integral,Brakke/PaperLib}.lean \
  LeanGeometry/GMT/Varifold/Integral.lean LeanGeometry/MeanCurvatureFlow/Brakke/{Basic,Integral}.lean \
  .lake/packages/FormalPapers/PaperLib/{MeasureTheory/Geometric/Varifold,Geometry/BrakkeFlow/IntegralBrakkeFlow}.lean
export LEAN_NUM_THREADS=1
echo 'LEAN_NUM_THREADS=1 lean -DautoImplicit=false -DwarningAsError=true --stdin'
for f in "$B"/{D,E,Puncture,NoExtension,Endpoints,Subunit}.lean test/LeanGeometryTests/BrakkeCompat.lean; do
  sha256sum "$f"
  lean -DautoImplicit=false -DwarningAsError=true --stdin < "$f"
  echo 'exit=0'
done
f=test/LeanGeometryTests/BrakkeMultiplicity.lean
sha256sum "$f"
echo 'Check registered test with appended transitive axiom queries'
{
  cat "$f"
  printf '\n#print axioms %s\n' integer_of_plane_weight weighted_plane stationary_integer_plane \
    plane_flow_iff disappearing_integer_plane initial_only half_weight_initial_only
} | lean -DautoImplicit=false -DwarningAsError=true --stdin
echo 'exit=0'
