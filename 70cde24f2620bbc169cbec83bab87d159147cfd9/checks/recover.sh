# W is a private working copy of this evidence folder, invoked from the trusted reviewed project.
set -euo pipefail
root=$PWD
test "$(git rev-parse HEAD)" = "$(cat "$W/final-head")"
d=$(mktemp -d)
branch=$(git branch --show-current)
git bundle create "$d/snapshot.bundle" "refs/heads/$branch"
git bundle verify "$d/snapshot.bundle"
git clone -q -b "$branch" "$d/snapshot.bundle" "$d/fresh"
cd "$d/fresh"
git fsck --strict --no-dangling
git rev-parse HEAD
sha256sum -c "$W/checks/locks.sha256"
mkdir .lake
ln -s "$root/.lake/packages" .lake/packages
test ! -d .lake/build && test ! -d compat/openga/.lake && test ! -d compat/qin/.lake
export LEAN_NUM_THREADS=2 LAKE_ARTIFACT_CACHE=false LAKE_CACHE_DIR="$d/cache"
unset LEAN_PATH
lean --version
python3 -B scripts/check_dependency_lock.py
mapfile -t args < <(jq -r '"+"+.module' "$W"/reviews/*.json)
test "${#args[@]}" -eq 9
lake --no-ansi --no-cache build --wfail "${args[@]}" +LeanGeometry.Compat.Varifold.Plane
bash "$W/replay.sh"
lake env lean -DwarningAsError=true -DautoImplicit=false --stdin < "$W/clients/HalfVsWeighted.lean"
echo "HalfVsWeighted passed"
test -z "$(git status --porcelain --untracked-files=all)"
