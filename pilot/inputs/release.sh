set -euo pipefail
source /workspace/P64/provision/fresh/env
url=https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst
date -u +%FT%TZ
curl -fsSL --retry 2 'https://api.github.com/repos/leanprover/lean4/releases/tags/v4.36.0' -o "$W/fresh/release.json"
jq -r '.assets[]|select(.name=="lean-4.36.0-linux.tar.zst")|[.name,.size,.digest]|@tsv' "$W/fresh/release.json"
curl -fsSL --retry 2 "$url" -o "$W/fresh/lean.zst"
h=$(jq -r '.assets[]|select(.name=="lean-4.36.0-linux.tar.zst")|.digest|ltrimstr("sha256:")' "$W/fresh/release.json")
echo "$h  $W/fresh/lean.zst" |sha256sum -c -
tar -I zstd -xf "$W/fresh/lean.zst" --strip-components=1 -C "$W/fresh/toolchain"
test "$(lean --githash)" = "$(jq -r .project.lean_revision docs/upstreams.json)"
lean --version;lake --version; date -u +%FT%TZ
