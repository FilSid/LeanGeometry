set -eu
source /workspace/P62/fresh/env
export TMPDIR=/tmp LEAN_PATH="$(cat $W/fresh/leanpath)"
for c in RankDrop Redundant Map1 Map2; do
 echo "Verifying $c"
 lean -DautoImplicit=false -DwarningAsError=true $W/clients/$c.lean
done
