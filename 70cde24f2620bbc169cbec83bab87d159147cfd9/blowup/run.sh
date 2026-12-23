#!/bin/bash
set -euo pipefail
here=/workspace/P6-BC/blowup
cd /workspace/LeanGeometry
export LEAN_PATH="$(cat /workspace/P6-BC/leanpath)"
export LEAN_NUM_THREADS=1
git rev-parse HEAD
lean --version
for f in "$@"; do
  printf 'lean -DautoImplicit=false -DwarningAsError=true %s/%s.lean\n' "$here" "$f"
  rc=0
  lean -DautoImplicit=false -DwarningAsError=true "$here/$f.lean" || rc=$?
  printf '%s.lean exit %d\n' "$f" "$rc"
  if [[ "$rc" != 0 ]]; then exit "$rc"; fi
done
git rev-parse HEAD
