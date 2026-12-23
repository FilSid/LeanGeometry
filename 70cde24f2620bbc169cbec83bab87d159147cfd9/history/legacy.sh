set -eu
h=$W/history
for mode in before after root; do
  prefix=
  test "$mode" != before || prefix="$(cat "$W/oldroot")/objects:"
  (
   echo module
   if test "$mode" = root; then echo import LeanGeometry; else grep '^import ' "$h/independent.md";fi
   grep '^#print axioms ' "$h/independent.md"
  ) | LEAN_PATH="$prefix$(cat "$W/leanpath")" lean -DwarningAsError=true -DautoImplicit=false --stdin > "$h/legacy-$mode.log"
done
test "$(grep -c 'depends on axioms' "$h/legacy-before.log")" = 17
cmp "$h/legacy-before.log" "$h/legacy-after.log"
cmp "$h/legacy-before.log" "$h/legacy-root.log"
echo '17 checks agree through both historical paths and the current root'
