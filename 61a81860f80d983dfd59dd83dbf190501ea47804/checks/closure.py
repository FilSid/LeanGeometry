from scripts.check_imports import *
library=sources(Path(LIB))
g={k:v & library.keys() for k,v in imports(library).items()}
print("outside root",sorted(library.keys()-closure(g,LIB)))
for m in ('','GMT.Varifold','GMT.Varifold.Basic','MeanCurvatureFlow','MeanCurvatureFlow.Brakke','MeanCurvatureFlow.Basic','Geometry.Submanifold.Variation','GMT.MeanCurvatureFlow.ChartCurvature'):
    mod='LeanGeometry'+('.' if m else '')+m
    deps=closure(g,mod)
    print(mod,len(deps),[s.split('.')[-1] for s in sorted(deps) if '.Ilmanen1995.' in s][:8],sum('.Ilmanen1995.' in s for s in deps))
