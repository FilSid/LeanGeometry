#!/usr/bin/env bash
set -eu
dir=/workspace/P6-A/variation
cd /workspace/LeanGeometry
revision=f2d5ae9cb53fabfc375861db1970cb97fe18b293
test "$(git rev-parse HEAD)" = "$revision"
sha256sum "$dir/centered.lean"
LEAN_PATH=$(cat /workspace/P6-A/leanpath) LEAN_NUM_THREADS=1 lean -DwarningAsError=true -DautoImplicit=false --stdin < "$dir/centered.lean"
echo "$dir/centered.lean exit=0"
test "$(git rev-parse HEAD)" = "$revision"
git rev-parse HEAD
