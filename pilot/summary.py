"""Compute timed intervals. Full arm includes dispatch and handoff but excludes common provisioning."""
from pathlib import Path
import json,re
root=Path(__file__).resolve().parent
rec=root/'record'
out={}
def merge(pairs):
 s=0;last=0
 for a,b in sorted(pairs):
  s+=max(0,b-max(last,a));last=max(b,last)
 return s
def stamp(path):return float(path.read_text().split()[0])
def cpu(path):return int(re.search(r'usage_usec (\d+)',path.read_text())[1])*1e-6
for arm,ids in zip('AB',json.loads((rec/'draw.json').read_text())['ids']):
 rows={}
 a=rec/(ids[0]+'.start')
 b=rec/(ids[2]+'.end')
 for id in ids:
  p=root/'labs'/id
  if not (p/'timing').exists():continue
  costs=[]
  commands=dict(x.split(' ',1) for x in (p/'commands').read_text().splitlines() if x.strip())
  t=(p/'timing').read_text()
  t=re.sub(r'\[1\]\+  Done +bench [^\n]*\n(?=cpu_user=)', '',t)
  for x in t.splitlines():
   m=re.fullmatch(r'([\d.]+) ([\d.]+) (\d+) cpu_user=([\d.]+) cpu_sys=([\d.]+) real=([\d.]+)',x)
   if not m:raise ValueError((id,x))
   cmd=commands[m[1]].replace(chr(92),'')
   # Both researchers built their initial dependencies asynchronously.
   service=' daemon ' in cmd
   bg=service or (id==ids[0] and cmd.startswith('lake build '))
   counted=not (id=='a4d5ed' and m[1]=='1798046755.306481531')
   costs.append([float(y) for y in m.groups()]+[service,bg,counted,cmd])
  stamps=[float(x) for x in (p/'session').read_text().splitlines() if re.match(r'^\d+\.\d+$',x)]
  rows[id]=dict(session=stamps,commands=len(costs),nonzero=sum(x[2]!=0 for x in costs),tool_union_ex_daemon=merge([(x[0],x[1]) for x in costs if not x[6]]),foreground=merge([(x[0],x[1]) for x in costs if not x[7]]),cpu_except_ambiguous=sum(x[3]+x[4] for x in costs if x[8]))
 result=dict(start=stamp(a),phases=rows)
 if b.exists():
  result.update(end=stamp(b),wall=stamp(b)-stamp(a),env_cpu=cpu(b)-cpu(a),research_to_exit=rows[ids[1]]['session'][-1]-stamp(a),review=stamp(b)-stamp(rec/(ids[2]+'.review')))
 for key in ['tool_union_ex_daemon','foreground','cpu_except_ambiguous','nonzero']:
  result[key]=sum(x[key] for x in rows.values())
 out[arm]=result
print(json.dumps(out,indent=2))
