from pathlib import Path
import time,subprocess as sp,os,hashlib,json,resource,itertools
output=Path('/lab/extra');output.mkdir()
base=Path('Transfer.lean').read_text()
assert base.count('sub_add_cancel (F M r)')==1
bad=base.replace('sub_add_cancel (F M r)','add_sub_cancel (F M r)')
warn=base+'\nset_option linter.unusedVariables true in\nprivate def unused (t : Nat) : Nat := 1\n'
doc=Path('Probe.lean')
def run(name,args,env=None):
 t=time.perf_counter();u=resource.getrusage( -1 )
 v=sp.run(args,capture_output=True,env=env,timeout=100)
 c=resource.getrusage(-1);dt=time.perf_counter()-t
 (output/name).write_bytes(v.stdout+v.stderr)
 print(name,v.returncode,round(dt,5),round(c.ru_utime+c.ru_stime-u.ru_utime-u.ru_stime,5),hashlib.sha256(doc.read_bytes()).hexdigest() if doc.exists() else '-',flush=True)
 return v
path=run('prepare',['lake','env','printenv','LEAN_PATH']).stdout.decode().strip()
env={**os.environ,'LEAN_PATH':path}
cc=['python3','.agents/skills/lean-orchestrator/scripts/pipeline/lean_check.py']
lean=['lean','-DautoImplicit=false','-DwarningAsError=true',str(doc)]
agent=sp.Popen(cc+['daemon','--root','.','--workers','1','--max-open','2','--idle-timeout','300'],stdout=(output/'server').open('w'),stderr=sp.STDOUT)
try:
 t=time.perf_counter()
 for j in range(60):
  if sp.run(cc+['status','--root','.'],capture_output=True).returncode==0:break
  time.sleep(0.2)
 else: raise RuntimeError('startup timeout')
 print('startup',time.perf_counter()-t,flush=True)
 for i,(src,order) in enumerate(zip((base,bad,base,warn,bad,base),('SDL','DLS','LSD','SLD','LDS','DSL'))):
  doc.write_text(src)
  for k in order:
   args={'S':cc+['check','--strict','--json','--root','.',str(doc)],'D':lean,'L':['lake','env',*lean]}[k]
   v=run(str(i)+k,args,env if k=='D' else None)
   assert (v.returncode==0)==(src==base)
   if k=='S':
    j=json.loads(v.stdout)
    assert j['mode']=='daemon' and not j['failure'] and not j['stale_imports'] and j['ok']==(src==base)
finally:
 run('stop',cc+['stop','--root','.']);agent.wait(timeout=30)
