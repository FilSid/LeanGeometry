#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd /workspace/LeanGeometry
out="$here/$1"
revision="$2"
test "$(git rev-parse HEAD)" = "$revision"
test -z "$(git status --short)"
bash "$here/run.sh" "$1" Paper Surface Rect GroupInputs Group Specialize Joint > "$out-clients.log"
git diff --stat 40736215147b127c8bde9fecc8697fa398019575 "$revision" > "$out/change.log"
git diff --exit-code 40736215147b127c8bde9fecc8697fa398019575 "$revision" -- LeanGeometry/Compat/Grassmannian LeanGeometry/Compat/Rectifiable/Surface.lean LeanGeometry/GMT/Varifold/Surface.lean LeanGeometry/Ilmanen1995/{SurfaceVarifold,IntegralSurfaceVarifold}.lean lean-toolchain lakefile.lean lake-manifest.json compat/openga > "$out/sources.diff"
export LEAN_PATH="$(cat /workspace/P6-BC/leanpath)"
export LEAN_NUM_THREADS=1
{
  git rev-parse HEAD
  grep -nE 'GrassmannianCompat|RectifiableCompat' test/LeanGeometryTests.lean
  for file in LeanGeometry/Compat/Grassmannian/{PaperLib,Surface}.lean LeanGeometry/Compat/Rectifiable/Surface.lean test/LeanGeometryTests/{GrassmannianCompat,RectifiableCompat}.lean; do
    sha256sum "$file"
    echo "lean -DautoImplicit=false -DwarningAsError=true $file"
    lean -DautoImplicit=false -DwarningAsError=true "$file"
    echo "exit=0"
  done
  git rev-parse HEAD
  test "$(git rev-parse HEAD)" = "$revision"
  test -z "$(git status --short)"
  echo "Verified on clean revision"
} > "$out/registered.log" 2>&1
cat "$out/registered.log"
