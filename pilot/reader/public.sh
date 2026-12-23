#!/usr/bin/env bash
# Use a fresh directory within the current one and a verified snapshot as input.
set -euo pipefail
E=$(realpath "${1:-../snapshot}")
h=2173b9e75bf482a6f8d441514309a97cc5674baa
s=f919e7f61f1fae4f7d07147ffc618a57dd9202ae
z=0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b
L=$E/$h/logs
g=https://raw.githubusercontent.com/aosunmath/GMT-stack/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations
p=https://raw.githubusercontent.com/google-deepmind/formal-papers/91adefe6461210c45db016e24d90cbff62062886
d=$(mktemp -d "$PWD/public.XXXXXX")
cd "$d"
echo "Public source checks in $d"
date -u +%FT%TZ
download(){
 echo "curl --disable --fail --silent --show-error --retry 2 $1 -o $2"
 mkdir -p "$(dirname "$2")"
 curl --disable --fail --silent --show-error --retry 2 "$1" -o "$2"
}
python3 -B -m zipfile -e "$E/$z/P6-accept-sources.zip" archived
download "$g/brakke-flow.tex" archived/P6-accept/math-compat/brakke-flow.tex
download "$g/rectifiability.tex" rectifiability.tex
for src in PaperLib/MeasureTheory/Geometric/Varifold.lean PaperLib/Geometry/BrakkeFlow/IntegralBrakkeFlow.lean; do
 download "$p/$src" "paper/$src"
 grep -F "/$src" "$E/$s/checks/second-look.log" | awk -v f="paper/$src" '{print $1"  "f}' | sha256sum -c -
done
sha256sum -c "$L/sources.sha256"
(cd archived/P6-accept && sha256sum -c SHA256SUMS >../../restored-zip.log)
test "$(grep -c ': OK$' restored-zip.log)" = 254
echo 'Oldest manifest passes with upstream chapter, 254/254'
while read -r digest url; do
 [[ "$url" = "$p/"* && "$url" != *..* ]]
 dest="paper/${url#"$p/"}"
 download "$url" "$dest"
 printf '%s  %s\n' "$digest" "$dest" | sha256sum -c -
done < "$L/flat-sources"
date -u +%FT%TZ
echo 'EXTERNAL CHECKS PASSED'
