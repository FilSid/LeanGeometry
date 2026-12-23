#!/usr/bin/env bash
set -eu
client=$(realpath "$(dirname "$0")/TangentClient.lean")
cd /workspace/LeanGeometry
head=$(git rev-parse --verify HEAD)
printf 'Revision %s\n' "$head"
git diff --exit-code "$head" -- LeanGeometry/GMT/Density/Basic.lean lean-toolchain lake-manifest.json lakefile.toml
git ls-tree "$head" LeanGeometry/GMT/Density/Basic.lean
git log -1 --format='Library file commit %H by %an' "$head" -- LeanGeometry/GMT/Density/Basic.lean
sha256sum "$client"
printf 'LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -DautoImplicit=false --stdin < %s\n' "$client"
result=0
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -DautoImplicit=false --stdin < "$client" || result=$?
printf 'Lean exit %d\n' "$result"
test "$head" = "$(git rev-parse --verify HEAD)"
git diff --exit-code "$head" -- LeanGeometry/GMT/Density/Basic.lean lean-toolchain lake-manifest.json lakefile.toml
exit "$result"
