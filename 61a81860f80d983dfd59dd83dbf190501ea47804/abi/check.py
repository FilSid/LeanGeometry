from pathlib import Path
from collections import Counter
import sys,re,csv
from functools import cache
sys.path.insert(0,'scripts/ilmanen_migration')
from audit import Dump,CHILDREN,sha
scr=Path(__file__).parent
old,new=[Dump(scr/f'{a}.jsonl') for a in ('old','new')]
newmods=set((scr/'new.mods').read_text().splitlines())-set((scr/'old.mods').read_text().splitlines())
newmods |= {'LeanGeometry.GMT.MeanCurvatureFlow.ChartCurvature','LeanGeometry.MeanCurvatureFlow.Basic','LeanGeometry.Geometry.Submanifold.Variation.VectorTransport','LeanGeometry.Geometry.Submanifold.Variation.MaterialVariation'}
def private(name):return name.split('.0.')[-1]
def sources(d):
 for n,r in d.decls.items():
  if r.line is None: continue
  if r.private and ('_aux_' in n or '.term' in n or '.«term' in n):continue
  yield n,r
mapprivate={
 'LeanGeometry.Geometry.Submanifold.Variation.Chart':'LeanGeometry.Ilmanen1995.VectorFirstVariation',
 'LeanGeometry.GMT.Varifold.Surface':'LeanGeometry.Ilmanen1995.SurfaceVarifold',
 'LeanGeometry.GMT.Rectifiable.SurfacePatches':'LeanGeometry.Ilmanen1995.StrongTangentProjectionPatches'
}
def rename(s):
 for m,prev in mapprivate.items():
  if s.startswith('_private.'+m+'.0.'):return s.replace('_private.'+m+'.0.','_private.'+prev+'.0.',1)
 return s
def levels(row,params):
 if not isinstance(row,list):return row
 if len(row)==2 and row[0]=='param':return ['param',params.index(row[1])]
 return [levels(sub,params) for sub in row]
@cache
def norm(data,node,params):
 if node is None:return '-'
 row=data.nodes[node].copy()
 if row[0] in ('forall','lam','let'):
  row[1]=re.sub(r'\._@\.LeanGeometry\..+?\.[0-9]+\._hygCtx\._hyg\.[0-9]+$', '._hyg',row[1])
 if row[0]=='const':row[1]=rename(row[1])
 stop=CHILDREN.get(row[0],len(row))
 return sha(levels(row[:stop],params)+[norm(data,i,params) for i in row[stop:]])
def fingerprint(data,name):
 d=data.decls[name]
 return sha([d.private,d.kind,len(d.levels),d.constructors,norm(data,d.type,tuple(d.levels)),norm(data,d.body,tuple(d.levels))])
counts=Counter(); diffs=[]; moved=set()
with (scr/'validated.tsv').open('w') as out:
 writer=csv.writer(out,delimiter='\t',lineterminator='\n')
 writer.writerow(['name','from','to','scope','kind','old fingerprint','new fingerprint','same'])
 for n,r in sorted(sources(new)):
  if r.module not in newmods: continue
  name=rename(n)
  if name not in old.decls: raise ValueError(('missing',name,n))
  o=old.decls[name]
  group='moved' if r.module!=o.module else 'direct'
  if group=='moved':moved.add(name)
  group+=' private' if r.private else ' public'
  before=fingerprint(old,name)
  after=fingerprint(new,n)
  ok=before==after
  counts[(group,r.kind,ok)] += 1
  writer.writerow([private(n),o.module,r.module,group,r.kind,before,after,ok])
  if not ok:
   print('DIFF',group,n, 'type same?',old.digest(o.type)==new.digest(r.type),'body same?',old.digest(o.body)==new.digest(r.body))
   diffs.append((name,n))
 for oldleaf,decl in [
     ('MaterialVariation','continuous_mul_of_tsupport_subset'),
     ('MaterialVariation','integral_cutoff_divergence_on_open'),
     ('VectorTransport','continuous_mul_of_tsupport_subset')]:
  name=f'_private.LeanGeometry.Geometry.Submanifold.Variation.{oldleaf}.0.LeanGeometry.GMT.MeanCurvatureFlow.{decl}'
  target=f'_private.LeanGeometry.Geometry.Submanifold.Variation.Chart.0.LeanGeometry.Ilmanen1995.{decl}'
  r=old.decls[name]
  t=new.decls[target]
  before=fingerprint(old,name)
  after=fingerprint(new,target)
  writer.writerow([private(name),r.module,t.module,'deduplicated private',r.kind,before,after,before==after])
  print('deduplicated',name,before==after)
  if before!=after:diffs.append((name,target))
print('total',counts)
print('moved declarations', len(moved))
print('unchanged',len([n for n,r in sources(new) if r.module in newmods and n not in moved and not r.private]))
p=scr/'moved.tsv'
with p.open('w') as f:
 f.write('visibility\tname\n')
 for n in sorted(moved): f.write(('private' if n.startswith('_private') else 'public')+'\t'+n+'\n')
assert not diffs
