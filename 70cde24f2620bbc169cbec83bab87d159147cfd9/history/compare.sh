set -euo pipefail
h=$W/history
prior=$(cat "$W/oldroot")
mapfile -t old < <(sed -E 's|^|LeanGeometry/|;s|/|.|g' "$h/old.log")
mapfile -t current < <(sed -E 's|\.lean$||;s|/|.|g' "$W/outside-inventory.txt")
for lvl in public full; do
  LEAN_PATH="$(cat "$W/leanpath")" lean -DwarningAsError=true --run "$h/Compare.lean" "$prior/objects" "$lvl" "${old[@]}" - "${current[@]}" > "$h/$lvl.tsv"
done
LEAN_PATH="$(cat "$W/leanpath")" lean -DwarningAsError=true --run "$h/CoverProofs.lean" "$prior/objects" > "$h/cover.log"
