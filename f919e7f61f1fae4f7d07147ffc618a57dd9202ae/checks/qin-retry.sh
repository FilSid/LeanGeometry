# From the temporary checkout, use a second already built checkout of the same locked Git input.
set -euo pipefail
unset LEAN_PATH
export LAKE_ARTIFACT_CACHE=false LAKE_CACHE_DIR="$PWD/../paper-cache" LEAN_NUM_THREADS=2
git rev-parse HEAD
cd papers/Tosatti-KAWA/QinBridge
p=DifferentialGeometry
test -L .lake/packages
old=$(readlink -f .lake/packages)
src="$1"
lock=$(jq -r '.packages[]|select(.name=="DifferentialGeometry")|.rev' lake-manifest.json)
url=$(jq -r '.packages[]|select(.name=="DifferentialGeometry")|.url' lake-manifest.json)
for pkg in "$old/$p" "$src";do
  test "$(git -C "$pkg" rev-parse HEAD)" = "$lock"
  test "$(git -C "$pkg" remote get-url origin)" = "$url"
  test -z "$(git -C "$pkg" status --porcelain --untracked-files=no)"
  cmp "$pkg/lean-toolchain" lean-toolchain
  echo "verified $p $lock $(git -C "$pkg" rev-parse HEAD^{tree})"
done
test ! -d "$old/$p/.lake/build"
test -f "$src/.lake/build/lib/lean/DifferentialGeometry/Geometry/Metric/BundlePullback.olean"
mv .lake/packages .lake/packages-incomplete
mkdir .lake/packages
for name in $(jq -r '.packages[]|select(.type=="git")|.name' lake-manifest.json);do
  if test "$name" = "$p"; then
    ln -s "$src" ".lake/packages/$name"
  else
    ln -s "$old/$name" ".lake/packages/$name"
  fi
done
sha256sum lake-manifest.json lean-toolchain lakefile.toml
driver=$(python3 -c 'import tomllib; print(tomllib.load(open("lakefile.toml","rb"))["testDriver"])')
lake --no-ansi --no-cache build --no-build --wfail @ "@/$driver"
lake env python3 ../scripts/check.py --jobs 1
cmp .lake/audit/axioms.tsv ../docs/qin-axioms.tsv
cmp .lake/audit/edges.tsv ../docs/qin-edges.tsv
sha256sum .lake/audit/{axioms,edges}.tsv
test -z "$(git status --porcelain)"
echo 'QinBridge compared'
