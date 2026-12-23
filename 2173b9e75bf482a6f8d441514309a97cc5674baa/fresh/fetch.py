import json, pathlib as p, concurrent.futures as cf, subprocess as sp, os, time
pins=json.load(open('lake-manifest.json'))['packages']
def run(it):
 name=it['name'].strip('«»')
 if it['type']!='git' or name=='FormalPapers':return
 d=p.Path('.lake/packages')/name; d.mkdir(exist_ok=True,parents=True)
 def call(*args):return sp.check_output(['git',*args],cwd=d,text=True,stderr=sp.STDOUT)
 try:
  if not (d/'.git').exists():
   call('init','-q');call('remote','add','origin',it['url'])
  if not (d/'.git/shallow').exists():call('fetch','--no-tags','--depth=1','origin',it['rev'])
  call('checkout','--detach',it['rev'])
  assert it['rev']==call('rev-parse','HEAD').strip() and not call('status','--porcelain')
  print(name,'verified',it['rev'],round(time.monotonic()-t,1),flush=True)
 except sp.CalledProcessError as e:print(name,'FAILED',e.output[-410:],flush=True)
t=time.monotonic()
with cf.ThreadPoolExecutor(4) as pool:list(pool.map(run,pins))
