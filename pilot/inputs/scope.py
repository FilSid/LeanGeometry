import sys,os
from pathlib import Path
sys.path.insert(0,'scripts')
from check_imports import imports
W=Path(os.environ['W'])
s=Path('lakefile.toml').read_text()
(W/'fresh/subset.toml').write_text(s[:s.index('# Audited PaperLib')]+s[s.index('[[lean_lib]]'):])
todo=set('LeanGeometryTests.SliceRectifiability LeanGeometryTests.FixedTimeSlice LeanGeometryTests.TangentPlane LeanGeometryTests.HalfPlaneTangent TauCeti.Geometry.MeasureTheory.Rectifiable.Basic Mathlib.Analysis.Calculus.ContDiff.RCLike'.split())
seen=set()
while todo:
    files={}
    for n in todo:
        first=n.split('.')[0]
        if first in ('Mathlib','Init','Lean','Std','Batteries'): continue
        fn=n.replace("OpenGACompat.","OpenGALib.").replace(".","/")+'.lean'
        prefix={'LeanGeometryTests':'test','LeanGeometry':'.','OpenGACompat':'.lake/packages/OpenGALib'}.get(first,'.lake/packages/'+first)
        files[n]=Path(prefix)/fn
    seen.update(todo)
    todo=set().union(*imports(files).values())-seen if files else set()
(W/'fresh/closure').write_text(''.join(i+'\n' for i in sorted(seen)))
(W/'fresh/mathlibs').write_text(''.join(i+'\n' for i in sorted(seen) if i.startswith('Mathlib.')))
