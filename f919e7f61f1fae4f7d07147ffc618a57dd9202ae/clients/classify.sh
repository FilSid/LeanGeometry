set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
git rev-parse HEAD
lean --version
p=test/LeanGeometryTests/BrakkeMultiplicity.lean
sha256sum "$p" "$d/Classification.lean.inc"
cat "$p" "$d/Classification.lean.inc" | lean -DautoImplicit=false -DwarningAsError=true --stdin
