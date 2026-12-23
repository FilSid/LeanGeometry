set -eu
source /workspace/P62/fresh/env
export TMPDIR=/tmp LEAN_PATH="$(cat "$W/fresh/leanpath")"
date -u
for c in Weight Integrated Axioms; do
 echo "Verifying $c"
 lean -DautoImplicit=false -DwarningAsError=true $W/clients/$c.lean
done
if lean -DautoImplicit=false -DwarningAsError=true $W/clients/WrongArea.lean >$W/logs/wrong-area 2>&1; then exit 1; fi
grep -im1 'error' $W/logs/wrong-area
date -u
