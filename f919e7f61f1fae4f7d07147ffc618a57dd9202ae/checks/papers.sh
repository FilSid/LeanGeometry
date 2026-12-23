# Local integration against P6 paper outputs at identical sources. Run in the restored checkout.
set -euo pipefail
unset LEAN_PATH
export LAKE_ARTIFACT_CACHE=false LAKE_CACHE_DIR="$PWD/../paper-cache" LEAN_NUM_THREADS=2
git rev-parse HEAD
paper=papers/Tosatti-KAWA
prev="$1"
diff -qr --exclude=.lake --exclude=.git "$paper" "$prev"
for p in "$paper" "$paper/QinBridge";do
  (
    cd "$p"
    echo "$p"
    lean --version
    sha256sum lean-toolchain lakefile.toml lake-manifest.json
    old="$prev${p#"$paper"}"
    for name in $(jq -r '.packages[]|select(.type=="git")|.name' lake-manifest.json);do
      pkg="$old/.lake/packages/$name"
      rev=$(jq -r --arg n "$name" '.packages[]|select(.name==$n)|.rev' lake-manifest.json)
      test "$(git -C "$pkg" rev-parse HEAD)" = "$rev"
      test -z "$(git -C "$pkg" status --porcelain --untracked-files=no)"
      echo "$name $rev"
    done
    mkdir .lake
    ln -s "$old/.lake/packages" .lake/packages
    cp -a "$old/.lake/build" .lake/
    driver=$(python3 -c 'import tomllib; print(tomllib.load(open("lakefile.toml","rb"))["testDriver"])')
    lake --no-ansi --no-cache build --no-build --wfail @ "@/$driver"
    if [ "$p" = "$paper" ]; then
      lake env python3 scripts/check.py --jobs 2
      cmp .lake/audit/axioms.tsv docs/axioms.tsv
      cmp .lake/audit/edges.tsv docs/edges.tsv
    else
      lake env python3 ../scripts/check.py --jobs 1
      cmp .lake/audit/axioms.tsv ../docs/qin-axioms.tsv
      cmp .lake/audit/edges.tsv ../docs/qin-edges.tsv
    fi
    sha256sum .lake/audit/{axioms,edges}.tsv
    echo "$p compared"
  )
done
test -z "$(git status --porcelain)"
