set -eu -o pipefail
dir="$A/final-audit"
invoke(){
  name=$1;shift
  echo "+ $*"
  "$@" > "$dir/$name.log" 2>&1 || { tail -10 "$dir/$name.log";exit 1; }
  grep '^Checked' "$dir/$name.log" || true
}
for p in test/independent/*.lean;do
  id=$(basename "$p" .lean)
  [ "$id" = LibraryAxioms ] && continue
  args=()
  if [ "$id" = LibraryAxioms ];then args+=(--run);fi
  invoke "$id" lean -DwarningAsError=true "${args[@]}" "$p"
done
invoke Starter lean -DautoImplicit=false -DwarningAsError=true examples/starter/GeometryStarter.lean
invoke Knowledge python3 scripts/check_knowledge_map.py
