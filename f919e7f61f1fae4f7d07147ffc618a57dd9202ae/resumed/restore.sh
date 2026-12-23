# Project source checkout at the reviewed revision. Recreate only the 187 handoff files.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
src=$(dirname "$(dirname "$here")")
rev=$(git rev-parse HEAD)
tmp=$(mktemp -d)
(cd "$here" && sha256sum --quiet -c client.sha256)
cp "$here/inputs.sha256" "$tmp/SHA256SUMS"
while read -r digest path; do
  [[ "$path" == "./$rev/"* && "$path" != *..* ]]
  mkdir -p "$tmp/$(dirname "$path")"
  if [[ "$path" = "./$rev/README.md" ]]; then
    cp "$here/initial-readme.txt" "$tmp/$path"
  else
    cp "$src/$path" "$tmp/$path"
  fi
done < "$tmp/SHA256SUMS"
bash "$here/replay.sh" "$tmp"
