# Run in the reviewed source. W points at a private copy of this evidence folder.
set -euo pipefail
root=$PWD
test "$(git rev-parse HEAD)" = "$(cat "$W/final-head")"
d=$(mktemp -d)
git clone --no-local -q "$root" "$d/project"
cd "$d/project"
git switch --detach "$(cat "$W/final-head")"
git fsck --strict --no-dangling
git rev-parse HEAD
sha256sum -c "$W/checks/locks.sha256"
mkdir .lake
ln -s "$root/.lake/packages" .lake/packages
test ! -d .lake/build && test ! -d compat/openga/.lake && test ! -d compat/qin/.lake
export LEAN_NUM_THREADS=3 LAKE_ARTIFACT_CACHE=false LAKE_CACHE_DIR="$d/cache"
unset LEAN_PATH
lean --version
python3 -B scripts/check_dependency_lock.py
mods=(LeanGeometry.GMT.Rectifiable.TangentTransfer LeanGeometryTests.TangentTransfer)
lake --no-ansi --no-cache build --wfail "${mods[@]/#/+}"
for mod in "${mods[@]}"; do
  for suffix in olean olean.private olean.server; do
    obj=".lake/build/lib/lean/${mod//.//}.$suffix"
    cmp "$obj" "$root/$obj"
    sha256sum "$obj"
  done
done
find .lake/build compat -name '*.olean' | LC_ALL=C sort
git status --short
