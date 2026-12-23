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
for f in "$@"; do
  path="$here/$f.lean"
  echo "$f"
  {
    git rev-parse HEAD
    lean --version
    sha256sum "$path"
    echo "LEAN_NUM_THREADS=1 lean -DautoImplicit=false -DwarningAsError=true --stdin < $f.lean"
    code=0
    lean -DautoImplicit=false -DwarningAsError=true --stdin < "$path" || code=$?
    echo "exit=$code"
    exit "$code"
  } | tee "$here/$f.log"
done
