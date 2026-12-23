#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "${LG_ROOT:-/workspace/LeanGeometry}"
if [[ -f "$here/../leanpath" ]]; then
  export LEAN_PATH="$(cat "$here/../leanpath")"
else
  export LEAN_PATH="${LEAN_PATH:?Supply LEAN_PATH from the pinned build}"
fi
export LEAN_NUM_THREADS=1
parent="test/LeanGeometryTests/BrakkeMultiplicity.lean"
extra="$here/HalfEnd.lean.inc"
{
  git rev-parse HEAD
  lean --version
  sha256sum "$parent" "$extra"
  echo 'cat test/LeanGeometryTests/BrakkeMultiplicity.lean HalfEnd.lean.inc | LEAN_NUM_THREADS=1 lean -DautoImplicit=false -DwarningAsError=true --stdin'
  code=0
  cat "$parent" "$extra" | lean -DautoImplicit=false -DwarningAsError=true --stdin || code=$?
  echo "exit=$code"
  exit "$code"
} | tee "$here/extra.log"
