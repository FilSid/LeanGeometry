#!/bin/bash
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
cd "${LG_REPO:-/workspace/LeanGeometry}"
export LEAN_PATH="${LG_LEAN_PATH:-$(cat "$d/../leanpath")}"
export LEAN_NUM_THREADS=1
git rev-parse HEAD
git status --porcelain
lean --version
for client in "$@"; do
  echo "lean -DautoImplicit=false -DwarningAsError=true --stdin < $client"
  sha256sum "$d/$client"
  lean -DautoImplicit=false -DwarningAsError=true --stdin < "$d/$client"
  echo "success $client"
done
git rev-parse HEAD
