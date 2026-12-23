#!/usr/bin/env bash
set -eu
cd /workspace/LeanGeometry
export LEAN_PATH="$(cat /workspace/P6-BC/leanpath)"
export LEAN_NUM_THREADS=1
git rev-parse HEAD
git status --porcelain
lean --version
for file in test/LeanGeometryTests/{VarifoldVariation,DensityCompat,PlaneVarifold,BrakkeCompat}.lean; do
  printf 'lean -DautoImplicit=false -DwarningAsError=true %s\n' "$file"
  lean -DautoImplicit=false -DwarningAsError=true "$file"
  echo 'Exit 0'
done
git rev-parse HEAD
git status --porcelain
