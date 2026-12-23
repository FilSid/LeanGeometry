import os, pathlib as p, subprocess as sp, json, tarfile, tempfile, collections,re
def out(*args): return sp.check_output([*args],text=True)
a='2b22c85444be823e052204b37bd1d9298de13c69'
b='70cde24f2620bbc169cbec83bab87d159147cfd9'
def graph(rev):
 with tempfile.TemporaryDirectory(dir=None) as x:
  d=p.Path(x)
  r=sp.Popen(['git','archive',rev,'LeanGeometry.lean','LeanGeometry','test'],stdout=sp.PIPE)
  with tarfile.open(fileobj=r.stdout,mode='r|') as tar:tar.extractall(d,filter='data')
  assert r.wait()==0
  l=sorted(d.rglob('*.lean'))
  o=json.loads(sp.check_output(['lean','--deps-json','--stdin'],input=''.join(f'{s}\n' for s in l),text=True))
  g={};body={};imports={}
  for k,v in zip(l,o['imports'],strict=True):
   assert not v['errors']
   name=str(k.relative_to(d))[:-5].removeprefix("test/").replace('/','.')
   src=k.read_text()
   body[name]=[s for s in src.splitlines() if s.strip() and not re.match('^(public |meta )?import |^/-!',s)]
   g[name]={f["module"] for f in v['result']['imports'] if f["isExported"]}
   imports[name]={f["module"] for f in v['result']['imports']}
  return g,body,imports
def closure(g,n):
 seen=set();q=[n]
 while q:
  s=q.pop()
  if s not in seen:
   seen.add(s);q.extend(g.get(s,[]))
 return seen
ga,ba,ia=graph(a);gb,bb,ib=graph(b)
print('heads',a,b)
for group in ['LeanGeometry.','LeanGeometryTests.','independent.']:
 select=lambda g:{m for m in g if m.startswith(group)}
 print(group,len(select(ga)),len(select(gb)),len(select(gb)-select(ga)),len(select(ga)-select(gb)), 'old files changed bodies', [n for n in select(ga) & select(gb) if ba[n]!=bb[n]])
for n in ['LeanGeometry','LeanGeometry.GMT.QValued','LeanGeometry.MeanCurvatureFlow','LeanGeometryTests']:
 print(n,'public closure',len(closure(ga,n)&ga.keys()),len(closure(gb,n)&gb.keys()),'all',len(closure(ia,n)&ia.keys()),len(closure(ib,n)&ib.keys()))
lost={n:sorted(closure(ga,n)-closure(gb,n)) for n in ga if n in gb and closure(ga,n)-closure(gb,n)}
print('lost',len(lost));print(list(lost.items())[:3])
print('public files added to root', sorted((closure(gb,'LeanGeometry')-closure(ga,'LeanGeometry'))&set(gb)))
for n in ['LeanGeometryTests','LeanGeometry']:
 print(n,'changed body',ba[n]!=bb[n],len(ba[n]),len(bb[n]))
for name in ga:
 if name in gb:
  diff=closure(ga,name)-closure(gb,name)
  for module in diff:
   assert module=='LeanGeometry.GMT.MeanCurvatureFlow.MaterialVariation'
   assert 'LeanGeometry.Geometry.Submanifold.Variation.MaterialVariation' in closure(gb,name)
for g in [ia,ib]:
 print('Test imports',len(g['LeanGeometryTests'] & {m for m in g if m.startswith('LeanGeometryTests.')}))
 missing={m for m in g if m.startswith('LeanGeometryTests.')} - g['LeanGeometryTests']
 for m in missing: print(m, sorted(n for n in g if m in g[n]))
 assert missing<=closure(g,'LeanGeometryTests')
print('local outside root',sorted(n for n in ib if n.startswith('LeanGeometry.') and n not in closure(ib,'LeanGeometry')))
print('B/C registered targets')
bc={l.split('\t')[2] for l in (p.Path(__file__).resolve().parents[1]/'scope.tsv').read_text().splitlines() if l.startswith(('B\t','C\t'))}
for n in sorted(bc|{'LeanGeometryTests.'+m for m in 'RectifiableCompat GrassmannianCompat TangentConeCompat HalfPlaneTangent VarifoldVariation PlaneVarifold DensityCompat BrakkeCompat'.split()}):
 print(n,len(closure(ib,n)&ib.keys()))
outs=(p.Path(__file__).resolve().parents[1]/'outside-inventory.txt').read_text().splitlines()
outs=[s[:-5].replace('/','.') for s in outs]
legacy=[s for s in outs if s in ga]
touched={n for n in ga.keys()|gb.keys() if n.startswith('LeanGeometry.') and (ba.get(n)!=bb.get(n) or ia.get(n)!=ib.get(n))}
print('old dependencies also changed, except 10 explicitly recompiled', set.union(*[closure(ia,n) for n in legacy]) & touched - set(legacy))
print('library counts and local direct edges and public closure, old then new')
for n in sorted(outs+['LeanGeometry']):
 print(n, n in ga,len(ga.get(n,[])),len(closure(ga,n)&ga.keys()),len(gb[n]),len(closure(gb,n)&gb.keys()))
