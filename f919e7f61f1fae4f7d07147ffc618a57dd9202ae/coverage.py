# Historical cross-check only. Run from the reviewed Git checkout against a writable evidence copy.
from pathlib import Path
import hashlib, json, csv, sys, subprocess as sp, collections, zipfile
sys.path.insert(0,'scripts')
import acceptance as acc,pr_certificate as pr,check_contribution as cc
d=Path(__file__).resolve().parent
t,b,start=[(d/f).read_text().strip() for f in ('final-head','base','start')]
def git(*cmd):return sp.check_output(['git',*cmd],text=True).strip()
assert git('rev-parse','HEAD')==t and not git('status','--porcelain')
assert git('merge-base',b,t)==b
p=d.parent
old='0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b'
a='f2d5ae9cb53fabfc375861db1970cb97fe18b293'
def table(f):return list(csv.DictReader(f.open(),delimiter='\t'))
scope=table(p/start/'scope.tsv')
extra=table(p/start/'history/extra.tsv')
external=table(p/start/'history/files.tsv')
s={x['declaration']:x for x in scope}
x={x['claim']:x for x in extra}
expected=sorted(set(s)|set(x))
assert (len(s),len(x),len(expected))==(101,5,106)
assert len(external)==32
assert git('rev-parse',t+':LeanGeometry')==git('rev-parse',start+':LeanGeometry')
assert not git('diff','--name-only',start,t,'--','LeanGeometry.lean','lean-toolchain','lake-manifest.json','docs/upstreams.json','lakefile.toml')
print('base',b,'head',t,'unchanged LeanGeometry tree since',start,git('rev-parse',t+':LeanGeometry'))
ms={v['module'].replace('.','/')+'.lean' for v in scope}
outer={row['path'] for row in external}
paths=git('diff','--name-only','--no-renames',b+'...'+t).splitlines()
assert len(ms)==24 and not ms&outer and {n for n in paths if n.startswith('LeanGeometry/')}==ms|outer
assert 'LeanGeometry.lean' in paths
print('paths without renames',len(paths),'library files',len(ms),'+',len(outer),'plus root')
print('counts',collections.Counter(v['group'] for v in scope))
for g in 'DE':
 print(g,collections.Counter(v['kind'] for v in scope if v['group']==g))
(d/'claims.txt').write_text(''.join(n+'\n' for n in expected))
reports=[(d/'certificates'/f'{i}.md').read_text().strip() for i in range(1,27)]
starter=(d/'starter-report.md').read_text().strip()
allr=reports+[starter]
req={'main','examples/starter'}
pr.validate_claims(expected)
checks=pr.check_coverage(req,expected,allr,t)
assert checks[-1]['log_sha256']==hashlib.sha256((d/'starter.log').read_bytes()).hexdigest()
seen={}
for i,r in enumerate(checks[:-1],1):
 raw=json.loads((d/'reviews'/f'{i:02}.json').read_text())
 assert all(r[k]==v for k,v in raw.items())
 keys=list(pr.claim_keys(r))
 for k in keys:
  assert k not in seen
  seen[k]=i
  if k in s:
   assert r['owners'][k]==s[k]['module']
   s[k]['review_record']=f'{t}/certificates/{i}.md'
  else:
   assert r['module']==x[k]['via'] and r['owners'][k.split('::')[-1]]==x[k]['owner']
 print('checked',i,r['module'],len(keys))
assert sorted(seen)==expected
print(len(seen),'distinct exact claims,',len(reports),'current reports plus Starter')
with (d/'scope.tsv').open('w') as f:
 w=csv.DictWriter(f,fieldnames=list(scope[0]),delimiter='\t',lineterminator='\n')
 w.writeheader();w.writerows(scope)
(d/'extra.tsv').write_text('claim\towner\tvia\tcertificate\n'+''.join(f"{k}\t{v['owner']}\t{v['via']}\t{seen[k]}\n" for k,v in x.items()))
def reject(fn):
 try:fn()
 except ValueError as e:return str(e)
 raise AssertionError('unexpected success')
for i,r in enumerate(checks[:-1]):
 msg=reject(lambda:pr.check_coverage(req,expected,allr[:i]+allr[i+1:],t))
 assert set(msg.removeprefix('No current certificate for ').split(', '))==set(pr.claim_keys(r))
print('all 26 single omissions rejected with exact missing claims')
print('without Starter',reject(lambda:pr.check_coverage(req,expected,reports,t)))
wrong=next(n for n in x if '::' in n)
print('wrong route',reject(lambda:pr.check_coverage(req,expected+['LeanGeometry.GMT::'+wrong.split('::')[1]],allr,t)))
with zipfile.ZipFile(p/old/'P6-accept-sources.zip') as z:
 stale=[z.read(f'P6-accept/certificates/{i}.md').decode().strip() for i in range(1,7)]
 stale.append(z.read('P6-accept/starter-report.md').decode().strip())
for src in [a,start]: stale.extend(f.read_text().strip() for f in (p/src/'certificates').glob('*.md'))
for r in stale:assert 'revision' in reject(lambda:pr.check_coverage(req,expected,allr+[r],t)).lower()
print('stale records rejected even as extras',len(stale))
import contextlib,io
files=list((d/'certificates').glob('*.md'))+[d/'starter-report.md']
for logs in ([],[d/'checks/locks.sha256']):
 with contextlib.redirect_stdout(io.StringIO()):
  msg=reject(lambda:cc.check(b,files,expected,logs,False))
 assert 'log' in msg.lower()
 print('missing or wrong Starter log',msg)
print('complete at recorded scope only')
