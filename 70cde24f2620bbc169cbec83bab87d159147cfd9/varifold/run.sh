#!/usr/bin/env bash
set -eu
cd /workspace/LeanGeometry
d=/workspace/P6-BC/varifold
export LEAN_PATH="$(cat /workspace/P6-BC/leanpath)"
export LEAN_NUM_THREADS=1
sha=$(git rev-parse HEAD)
for f in "$@"; do
  log="$d/logs/${f}-${sha}-$(date -u +%Y%m%dT%H%M%SZ).log"
  code=0
  {
    printf 'SHA %s\n' "$sha"
    printf 'LEAN_PATH=%s\nLEAN_NUM_THREADS=%s\n' "$LEAN_PATH" "$LEAN_NUM_THREADS"
    lean --version
    sha256sum "$d/$f.lean"
    printf 'lean -DautoImplicit=false -DwarningAsError=true %s\n' "$d/$f.lean"
    lean -DautoImplicit=false -DwarningAsError=true "$d/$f.lean" || code=$?
    printf 'Exit %s\n' "$code"
    git rev-parse HEAD
  } >"$log" 2>&1
  echo "$log"
  tail -n +4 "$log"
  if test "$code" -ne 0; then exit "$code"; fi
done
