"""Offline PR intake on the recorded diff. All GitHub payloads are local fixtures."""
import subprocess as sp,sys,hashlib
from pathlib import Path
sys.path.insert(0,'scripts')
import pr_certificate as pr, ci_scope
q=Path(__file__).resolve().parents[1]
head,base=[(q/f).read_text().strip() for f in ('final-head','base')]
def git(*cmd):return sp.check_output(['git',*cmd],text=True).strip()
assert git('rev-parse','HEAD')==head
rows=git('diff','--no-renames','--name-status',base+'...'+head).splitlines()
files=[{'filename':n,'status':{'M':'modified','D':'removed','A':'added'}[k]} for k,n in (line.split('\t') for line in rows)]
print('OFFLINE ONLY',base,head)
print('bootstrap missing at base',sorted({'scripts/ci_scope.py','scripts/pr_certificate.py'}-set(git('ls-tree','-r','--name-only',base,'scripts').splitlines())))
tracked=git('ls-files','--',':(glob)papers/**/lakefile.toml',':(glob)papers/**/lakefile.lean').splitlines()
checked={'.'}|{str(Path(f).parent) for f in tracked}
assert checked==ci_scope.ALL
print('bootstrap checks',sorted(checked),'report scopes',sorted(pr.required_scopes(files)))
repo='offline/fixture'
number=1
root=f'repos/{repo}'
ep=root+'/pulls/1'
claims=(q/'claims.txt').read_text().splitlines()
reports=[(q/'certificates'/f'{i}.md').read_text().strip() for i in range(1,27)]
reports.append((q/'starter-report.md').read_text().strip())
body='\n'.join(['Claim: '+n for n in claims]+[f'Certificate: https://github.com/{repo}/pull/1#issuecomment-{i}' for i in range(1,28)])
print('body chars',len(body),'largest comment chars',max(map(len,reports)))
def trial(mode='valid'):
 hits=0
 def fetch(path):
  nonlocal hits
  if path==ep:
   hits+=1
   return {'head':{'sha':head},'base':{'sha':base,'ref':'main','repo':{'full_name':repo}},'state':'open','changed_files':len(files),'body':body+(' changed' if hits>1 and mode=='edit' else '')}
  if '/files?' in path:
   page=int(path.split('=')[-1])
   out=files[(page-1)*100:page*100]
   return out[:-1] if page==2 and mode=='short' else out
  idx=int(path.split('/')[-1])
  text=reports[idx-1]
  if idx==2 and mode=='stale':text=text.replace(head,base)
  if idx==3 and mode=='prose':text=text.replace('Claim       ','Claim       [modified] ')
  return {'body':text.replace('\n','\r\n'),'issue_url':'https://api.github.com/'+root+'/issues/'+('2' if mode=='foreign' else '1')}
 return pr.collect(repo,number,head,base,fetch,checked={'.'} if mode=='scope' else checked)
r,c,v=trial()
assert list(r.values())==reports and c==claims and len(v)==27
print('inputs',len(rows),'paths over',(len(rows)+99)//100,'pages,',len(r),'records normalized exactly,',len(c),'claims')
for k in 'edit short stale foreign scope'.split():
 try:trial(k)
 except ValueError as e:print(k,'rejected',e)
 else:raise AssertionError(k)
r2,_,_=trial('prose')
assert r2['3']!=r['3']
for label,item in [('original',r),('non-structural edit',r2)]:
 print(label,'passes format, SHA256 of normalized body 3',hashlib.sha256(item['3'].encode()).hexdigest())
print('Compare original evidence digest separately. No GitHub request or real PR.')
