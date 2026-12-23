#!/usr/bin/env bash
set -eu
out=$(realpath "$(dirname "$0")")
cd /workspace/LeanGeometry
head=f2d5ae9cb53fabfc375861db1970cb97fe18b293
old=0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b
test "$(git rev-parse --verify HEAD)" = "$head"
printf 'Reviewed base %s\nReviewed final %s\n' "$old" "$head"
git diff --name-status "$old" "$head"
git diff --exit-code "$old" "$head" -- LeanGeometry LeanGeometry.lean compat lean-toolchain lake-manifest.json lakefile.toml
test -z "$(git status --porcelain --untracked-files=all)"
git ls-tree "$head" LeanGeometry/GMT/Density/Basic.lean LeanGeometry/GMT/Rectifiable/Density.lean test/LeanGeometryTests/PlaneVarifold.lean
git log -1 --format='Source commit %H by %aN' "$head" -- LeanGeometry/GMT/Density/Basic.lean
export LEAN_NUM_THREADS=1
export LEAN_PATH=$(cat "$out/../leanpath")
printf 'LEAN_NUM_THREADS=%s\nLEAN_PATH=%s\n' "$LEAN_NUM_THREADS" "$LEAN_PATH"
lean --version
for file in "$out/Independent.lean" "$out/TangentClient.lean" test/LeanGeometryTests/PlaneVarifold.lean
do
  sha256sum "$file"
  printf 'lean -DwarningAsError=true -DautoImplicit=false --stdin < %s\n' "$file"
  result=0
  lean -DwarningAsError=true -DautoImplicit=false --stdin < "$file" || result=$?
  printf 'Lean exit %d\n' "$result"
  test "$result" -eq 0
  test "$(git rev-parse --verify HEAD)" = "$head"
done
test -z "$(git status --porcelain --untracked-files=all)"
printf 'All three strict checks passed on clean %s\n' "$head"
