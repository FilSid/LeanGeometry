from pathlib import Path
from statistics import median
import json
r=Path(__file__).resolve().parent
a={}
for line in (r/'record/extra').read_text().splitlines():
 k,*v=line.split()
 if k=='startup':start=float(v[0]); continue
 if k=='prepare':env=float(v[1]);continue
 if k=='stop':stop=float(v[1]); continue
 a[k]=v
for i in range(6):
 assert len({a[str(i)+m][-1] for m in 'SDL'})==1
 for m in 'SDL':
  k=str(i)+m
  assert int(a[k][0])==int(i in (1,3,4))
  t=(r/'post/extra'/k).read_text()
  if m=='S':
   j=json.loads(t)
   assert j['mode']=='daemon' and j['ok']==(i in (0,2,5)) and not j['failure'] and not j['stale_imports']
  if i in (1,4):assert 'mismatch' in t.lower() or 'failed' in t.lower()
  if i==3:assert 'unused' in t.lower()
for k,prep in [('S',start+stop),('D',env),('L',0)]:
 v=[float(a[str(i)+k][1]) for i in range(6)]
 print(k,v,'median(last 5)',median(v[1:]),'additional setup/stop',prep,'sum with setup',sum(v)+prep)
