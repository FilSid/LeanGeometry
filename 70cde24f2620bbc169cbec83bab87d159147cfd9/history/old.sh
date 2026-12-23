set -euo pipefail
d="$(mktemp -d)"
echo "$d" > "$W/oldroot"
base=$(cat "$W/base")
git archive "$base" LeanGeometry | tar -xC "$d"
export LEAN_PATH="$d/objects:$(cat "$W/leanpath")"
python3 - "$d" <<'PY'
import sys,pathlib,os
from pathlib import Path as P
out=P(sys.argv[1])/'objects'
source=P('.lake/build/lib/lean').resolve()
for f in (source/'LeanGeometry').rglob('*'):
 if not f.is_file() or f.suffix not in ('.olean','.private','.server','.ir'):continue
 rel=f.relative_to(source)
 if rel.as_posix().split('.')[0]+'.lean' in (P(os.environ['W'])/'outside-inventory.txt').read_text().splitlines():continue
 dst=out/rel
 dst.parent.mkdir(parents=True,exist_ok=True)
 dst.symlink_to(f)
PY
cd "$d"
for name in Ilmanen1995/{VectorFirstVariation,FixedGaussianChartVariation} Huisken1990/ClassicalFlow GMT/MeanCurvatureFlow/{GeneralFlow,MaterialVariation,VectorTransport,VectorClosedVariation,GaussianTransport,GeneralGaussianMonotonicity} GMT/QValued;do
  echo "$name"
  obj="objects/LeanGeometry/$name.olean"
  mkdir -p "$(dirname "$obj")"
  lean -DautoImplicit=false -DwarningAsError=true -o "$obj" "LeanGeometry/$name.lean"
done
