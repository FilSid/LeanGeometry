#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd /workspace/LeanGeometry
dir="$here/$1"
mkdir -p "$dir"
git rev-parse HEAD > "$dir/revision"
export LEAN_PATH="$(cat /workspace/P6-BC/leanpath)"
export LEAN_NUM_THREADS=1
{
  date -u
  cat "$dir/revision"
  lean --version
  git status --short
  git -C .lake/packages/OpenGALib rev-parse HEAD
  git -C .lake/packages/FormalPapers rev-parse HEAD
  git -C .lake/packages/TauCeti rev-parse HEAD
  git -C .lake/packages/mathlib rev-parse HEAD
  sha256sum lake-manifest.json lean-toolchain LeanGeometry/Compat/Grassmannian/{PaperLib,Surface}.lean LeanGeometry/Compat/Rectifiable/Surface.lean LeanGeometry/Ilmanen1995/{SurfaceVarifold,IntegralSurfaceVarifold}.lean LeanGeometry/GMT/Varifold/Surface.lean compat/openga/.lake/build/openga-src/OpenGACompat/GeometricMeasureTheory/Grassmannian.lean .lake/packages/FormalPapers/PaperLib/MeasureTheory/Geometric/ProjectionGrassmannian.lean .lake/packages/TauCeti/TauCeti/Geometry/MeasureTheory/Rectifiable/Basic.lean
  echo "LEAN_PATH=$LEAN_PATH"
  echo "LEAN_NUM_THREADS=$LEAN_NUM_THREADS"
} > "$dir/inputs.log"
shift
status=0
for file in "$@"; do
  {
    sha256sum "$here/$file.lean"
    echo "lean -DautoImplicit=false -DwarningAsError=true $here/$file.lean"
    if lean -DautoImplicit=false -DwarningAsError=true "$here/$file.lean"; then
      echo "exit=0"
    else
      echo "exit=$?"
      status=1
    fi
  } > "$dir/$file.log" 2>&1
  cat "$dir/$file.log"
done
exit "$status"
