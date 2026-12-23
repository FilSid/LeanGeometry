set -euo pipefail
cd "$R"
T=$(mktemp -d /workspace/scratch/p6-starter.XXXXXXXX)
echo "$T" > "$A/starter-path"
git archive "$(cat "$A/final-head")" |tar -xf - -C "$T"
cd "$T"
mkdir -p examples/starter/.lake/packages .lake
ln -s "$R/.lake/packages" .lake/packages
jq -r '.packages[]|select(.type=="git")|[.name,.rev,.url]|@tsv' lake-manifest.json |while read -r name hash url;do
 name=${name//[«»]/}
 p="$R/.lake/packages/$name"
 test "$(git -C "$p" rev-parse HEAD)" = "$hash"
 test "$(git -C "$p" remote get-url origin)" = "$url"
 test -z "$(git -C "$p" status --porcelain --untracked-files=no)"
 ln -s "$p" "examples/starter/.lake/packages/$name"
 echo "$name $hash"
done
