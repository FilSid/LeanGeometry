import hashlib,json,os,subprocess,shlex,re
from pathlib import Path
a=Path(__file__).resolve().parent
root=Path((a/'starter-path').read_text().strip())
rev=(a/'final-head').read_text().strip()
package="examples/starter"
d=root/package
env=os.environ | {"LAKE_ARTIFACT_CACHE":"false","LAKE_CACHE_DIR":str(root/".cache"),"MATHLIB_NO_CACHE_ON_UPDATE":"1","LEAN_NUM_THREADS":"1"}
record={"revision":rev,"package":package}
log=open(a/"starter.log","w",encoding='utf-8')
def write(x): print(x,file=log,flush=True)
def run(cmd,txt=None,wd=d):
 write(f"[{wd.relative_to(root)}] $ {cmd}")
 if txt:write("BEGIN STDIN\n"+txt+"END STDIN")
 p=subprocess.run(shlex.split(cmd), cwd=wd,input=txt,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env,text=True)
 write(p.stdout)
 write(f"exit {p.returncode}")
 p.check_returncode()
 return p.stdout
write('package '+package+'\nrevision '+rev)
write("Local Git dependencies verified before use. Shared upstream outputs, empty local build and private cache. LAKE_ARTIFACT_CACHE=false MATHLIB_NO_CACHE_ON_UPDATE=1 LEAN_NUM_THREADS=1")
run('lean --version')
run('lake --version')
opts='-DautoImplicit=false -DwarningAsError=true'
read='lake env lean '+opts+' --stdin'
build='lake --keep-toolchain build --wfail'
client='lake env lean '+opts+' GeometryStarter.lean'
light='lake -f examples/starter/mathlib.toml --wfail lean examples/starter/GeometryStarter.lean -- '+opts
test="""module
import GeometryStarter
import LeanGeometry.MeanCurvatureFlow.Gaussian
open LeanGeometry.Huisken1990
example {E : Type*} [NormedAddCommGroup E] (n : ℕ) (x : E)
    {t t₀ w : ℝ} (ht : t < t₀) (hw : 0 < w) :
    0 < w * backwardGaussian n t₀ x t :=
  mul_pos hw (backwardGaussian_pos n ht x)
example : 0 < (1 : ℝ) * backwardGaussian 0 1 (0 : ℝ) 0 :=
  mul_pos one_pos (backwardGaussian_pos 0 zero_lt_one _)
"""
source=(d/'GeometryStarter.lean').read_text()
assert source.count("example {")==1
ax=source.replace("example {","theorem starterWeightProbe {").replace("import LeanGeometry", "import Mathlib.Util.AssertNoSorry\nimport LeanGeometry")+"""
assert_no_sorry starterWeightProbe
#print axioms starterWeightProbe
#print axioms LeanGeometry.Huisken1990.backwardGaussian_pos
"""
for name,cmd,txt in [('build',build,None),('tests',read,test),('client',client,None),('axioms',read,ax)]:
 out=run(cmd,txt)
 rec={'command':cmd,'exit':0}
 if txt:
  (a/f"starter-{name}.lean").write_text(txt)
  rec['command']+=f' < "$A/starter-{name}.lean"'
 if name=='axioms':
  found=re.findall(r'depends on axioms:\s*\[([^\]]+)\]',out)
  assert len(found)==2, out
  rec['used']=sorted({x.strip() for s in found for x in s.split(',')})
  assert set(rec['used'])<={'Classical.choice','propext','Quot.sound'}
 if name=='client':
  run(light,wd=root)
  rec['command']+=" && (cd ../.. && "+light+")"
 record[name]=rec
def deps(p):return {x['name']:(x['url'],x['rev']) for x in json.loads((p/'lake-manifest.json').read_text())['packages'] if x['type']=='git'}
assert deps(root)==deps(d)
assert (root/'lake-manifest.json').read_bytes()==subprocess.check_output(['git','show',rev+':lake-manifest.json'],cwd=os.environ['R'])
write('Verified '+str(len(deps(root)))+' inherited Git dependency revisions and unchanged root manifest')
log.close()
record['log_sha256']=hashlib.sha256((a/'starter.log').read_bytes()).hexdigest()
(a/'starter-checks.json').write_text(json.dumps(record,indent=2)+'\n')
print(record)
