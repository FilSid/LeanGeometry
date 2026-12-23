"""Reconstruct candidate source inputs under a fresh directory. No Lean or patch application."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib, json, os, pathlib, subprocess as sp, sys, tempfile
P=pathlib.Path
R=P(sys.argv[1] if len(sys.argv)>1 else '../recovered').resolve()
E=P(sys.argv[2] if len(sys.argv)>2 else '../snapshot').resolve()/'research'/'upgrade'
W=P(tempfile.mkdtemp(dir=P.cwd(),prefix='migration.'))
print('UTC', datetime.now(timezone.utc),W)
def run(*args,wd=W):
    print(wd,' '.join(map(str,args)))
    return sp.check_output(args,cwd=wd)
for patch,rev in [('4.37.0','b31af6e75a6d27c1f2aec35adf052b9e53dde15e'),('4.38.0-rc2','b31af6e75a6d27c1f2aec35adf052b9e53dde15e'),('4.37-trace','cef5d789161398ee9c1db6940784755faa78dde7'),('4.37-compat','f2d5ae9cb53fabfc375861db1970cb97fe18b293')]:
    d=W/patch
    d.mkdir()
    inputs=[s.split(' a/',1)[1] for s in (E/(patch+'.patch')).read_text().splitlines() if s.startswith('--- a/')]
    assert inputs and all(s.endswith('.lean') and not s.startswith('/') and '..' not in s for s in inputs)
    print(patch,len(inputs),'paths extracted from git archive',rev)
    archive=sp.check_output(['git','-C',R,'archive',rev,'--',*inputs])
    sp.run(['tar','-x'],cwd=d,input=archive,check=True)
    run('git','apply','--check',E/(patch+'.patch'),wd=d)
M=json.loads((E/'paperlib'/'merged.json').read_text())
assert M['base']=='91adefe6461210c45db016e24d90cbff62062886'
assert M['rev']=='147a587fa6107c25dde3dc9ec88d9af9872530c8'
assert len(M['modules'])==48
assert sorted(k for k,r in M['modules'].items() if r['source']==M['base'])==sorted((E/'paperlib'/'only-missing.txt').read_text().splitlines())
d=W/'merged'
def get(item):
    name,record=item
    rev=record['source']
    assert rev in (M['base'],M['rev']) and name.startswith('PaperLib/') and '..' not in name and name.endswith('.lean')
    url='https://raw.githubusercontent.com/google-deepmind/formal-papers/'+rev+'/'+name
    data=sp.check_output(['curl','--disable','--fail','--silent','--show-error','--retry','2',url])
    oid=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
    assert oid==record['blob'],name
    f=d/name
    f.parent.mkdir(parents=True,exist_ok=True)
    f.write_bytes(data)
    return oid+' '+url
with ThreadPoolExecutor(max_workers=4) as pool:
    for printed in pool.map(get,M['modules'].items()): print(printed)
print('48/48 exact source blob IDs for 12 older and 36 newer inputs')
run('git','apply','--check',E/'paperlib'/'4.37-all.patch',wd=d)
print('All five static patch checks passed. No patch was applied. UTC',datetime.now(timezone.utc))
