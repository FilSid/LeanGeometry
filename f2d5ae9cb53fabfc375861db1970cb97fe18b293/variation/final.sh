#!/usr/bin/env bash
set -eu
dir=/workspace/P6-A/variation
cd /workspace/LeanGeometry
export LEAN_NUM_THREADS=1
export LEAN_PATH=$(cat /workspace/P6-A/leanpath)
revision=f2d5ae9cb53fabfc375861db1970cb97fe18b293
test "$(git rev-parse HEAD)" = "$revision"
git rev-parse HEAD
git diff --exit-code 0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b HEAD -- LeanGeometry LeanGeometry.lean lake-manifest.json lakefile.toml lean-toolchain compat
sha256sum LeanGeometry/GMT/Varifold/FirstVariation.lean
lean --version
echo 'LEAN_NUM_THREADS=1 lean -DwarningAsError=true -DautoImplicit=false --stdin'
for file in "$dir/client.lean" "$dir/wrong-sign.txt" test/LeanGeometryTests/VarifoldVariation.lean test/LeanGeometryTests/PlaneVarifold.lean ; do
  s=0
  sha256sum "$file"
  lean -DwarningAsError=true -DautoImplicit=false --stdin < "$file" || s=$?
  echo "$file exit=$s"
  if [ "$file" = "$dir/wrong-sign.txt" ]; then test "$s" = 1 ; else test "$s" = 0 ; fi
done
test "$(git rev-parse HEAD)" = "$revision"
git rev-parse HEAD
