# From the clean reviewed LeanGeometry checkout with the pinned imports prepared.
set -euo pipefail
D=$(mktemp -d)
export LEAN_PATH=$(lake env printenv LEAN_PATH)
printf 'HEAD %s\n' "$(git rev-parse HEAD)"
lean --version
for sub in Varifold/FirstVariation Density/Basic Rectifiable/TangentPlane; do
  mod=LeanGeometry/GMT/$sub
  mkdir -p "$D/$(dirname "$mod")"
  git show "HEAD:$mod.lean" > "$D/$mod.lean"
  cmp "$D/$mod.lean" "$mod.lean"
  printf 'strict fresh source %s\n' "$mod"
  (cd "$D"; lean -DautoImplicit=false -DwarningAsError=true -o "$mod.olean" "$mod.lean")
  for suffix in olean olean.private olean.server; do
    test -s "$D/$mod.$suffix"
    sha256sum "$D/$mod.$suffix" ".lake/build/lib/lean/$mod.$suffix"
  done
done
