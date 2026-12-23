"""Exercise Lake --packages in a prepared disposable layout. Read sparse blobs from exact pins."""
from pathlib import Path
import os,sys,shutil,json,subprocess as sp,hashlib,time
D=Path(__file__).resolve().parent
S=Path(sys.argv[1]).resolve()
if not S.exists():
    S.mkdir()
    (S/'.lake').mkdir()
    (S/'.lake/packages').symlink_to(Path.cwd()/'.lake/packages',target_is_directory=True)
    for file in ['lakefile.toml','lean-toolchain','lake-manifest.json']:shutil.copy2(file,S/file)
    shutil.copytree('compat',S/'compat',symlinks=True)
assert not (S/'.git').exists() and (S/'.lake/packages').is_symlink()
R=Path.cwd()
sys.path.insert(0,str(R))
from scripts.prepare_paperlib_checkout import closure
os.environ.update(LAKE_CACHE_DIR=str(S/'flat-cache'),LAKE_ARTIFACT_CACHE='false',LAKE_NO_CACHE='true',GIT_NO_LAZY_FETCH='1')
m=json.loads((R/'lake-manifest.json').read_text())
target='PaperLib.Geometry.BrakkeFlow.FlatBrakkeFlow'
pkgs=[];rec=dict(revs={},calls=[])
for row in m['packages']:
    if not row.get('url','').removesuffix('.git').endswith(('/formal-papers','/TauCeti')):continue
    name=row['name']
    pkg=R/m['packagesDir']/name
    out=S/'optional'/name
    def git(*args):return sp.check_output(['git','-C',str(pkg),*args])
    assert git('rev-parse','HEAD').decode().strip()==row['rev']
    assert not git('status','--porcelain','--untracked-files=no')
    rec['revs'][name]=row['rev']
    ns='PaperLib' if 'formal-papers' in row['url'] else 'TauCeti'
    if not out.exists():
        shutil.copytree(pkg/ns,out/ns)
        for fname in [row['configFile'],row['manifestFile'],'lean-toolchain',ns+'.lean']:shutil.copy2(pkg/fname,out/fname)
        shutil.copytree(pkg/'.lake/build/lib',out/'.lake/build/lib')
    shutil.copytree(pkg/'.lake/build/ir',out/'.lake/build/ir',dirs_exist_ok=True,ignore=shutil.ignore_patterns('*.setup.json'))
    if ns=='PaperLib':
        more=closure(pkg,row['rev'],D/'Flat.lean')
        rec['additional']={}
        for f in more:
            rel=f[1:]
            if (pkg/rel).is_file():continue
            src=git('show',row['rev']+':'+rel)
            rec['additional'][rel]=hashlib.sha256(src).hexdigest()
            (out/rel).parent.mkdir(exist_ok=True,parents=True)
            (out/rel).write_bytes(src)
    pkgs.append(dict(type='path',dir=str(out),**{k:row[k] for k in ['scope','name','manifestFile','configFile','inherited']}))
assert len(pkgs)==2
(S/'optional.json').write_text(json.dumps(dict(version=m['version'],packages=pkgs)))
shutil.copy2(D/'Flat.lean',S/'Flat.lean')
def call(label,args,expect=0):
    st=time.monotonic()
    p=sp.run(['lake','--packages=optional.json',*args],cwd=S,stdout=sp.PIPE,stderr=sp.STDOUT,timeout=420)
    (D/(label+'.log')).write_bytes(p.stdout)
    rec['calls'].append(dict(label=label,args=args,rc=p.returncode,wall=time.monotonic()-st))
    (D/'flat.json').write_text(json.dumps(rec,indent=1))
    print(label,rec['calls'][-1],p.stdout[-550:],flush=True)
    assert p.returncode==expect
call('flat-build',['build','--wfail','+'+target])
call('flat-client',['--no-build','lean','Flat.lean','--','-DwarningAsError=true','-DautoImplicit=false'])
call('flat-deps',['--json','--no-build','query','+'+target+':transImports'])

bad=(D/'Flat.lean').read_text().replace('X = 1 ↔','X = 0 ↔')
assert bad!=(D/'Flat.lean').read_text()
(S/'Reversed.lean').write_text(bad)
call('flat-negative',['--no-build','lean','Reversed.lean','--','-DwarningAsError=true','-DautoImplicit=false'],1)
