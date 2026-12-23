"""Offline evidence checks for the specified P6 snapshot, using Python 3.11+ and Git.
Input layout is P62/{code,evidence,review/ev}. Run with python3 -B, never -O.
Only private scratch files and audit outputs are written in review/ev."""
from pathlib import Path
from collections import Counter
import csv, io, json, hashlib, os, re, shutil, subprocess as sp, sys, tempfile, zipfile
if not __debug__: raise RuntimeError("Enable assertions.")
OUT=Path(__file__).resolve().parent
C=OUT.parents[1]/"code"
E=OUT.parents[1]/"evidence"
os.environ.update(GIT_OPTIONAL_LOCKS="0",GIT_NO_LAZY_FETCH="1",GIT_TERMINAL_PROMPT="0",PYTHONDONTWRITEBYTECODE="1")
os.chdir(C)
S="b69f52c3292e2a958bca31bde1a04c6713e31c1b"
M="2b22c85444be823e052204b37bd1d9298de13c69"
V=["0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b","f2d5ae9cb53fabfc375861db1970cb97fe18b293","70cde24f2620bbc169cbec83bab87d159147cfd9","f919e7f61f1fae4f7d07147ffc618a57dd9202ae"]
Z,A,B,F=V
def sha(data):return hashlib.sha256(data).hexdigest()
def git(*args):return sp.check_output(["git","--no-optional-locks",*args],cwd=C)
def gt(*args):return git(*args).decode().strip()
def data(v,path):return git("cat-file","blob",f"{v}:{path}")
def manifest(p):
    items=[s.split('  ',1) for s in p.read_text().splitlines()]
    d={k.removeprefix('./'):val for val,k in items}
    assert len(d)==len(items) and all(re.fullmatch('[a-f0-9]{64}',v) for v in d.values())
    return d
def listing(d):
    assert not any(p.is_symlink() for p in d.rglob('*'))
    return {p.relative_to(d).as_posix() for p in d.rglob('*') if p.is_file()}
def hashes(root,d):
    for k,v in d.items():
        assert k in listing_cache[root] and sha((root/k).read_bytes())==v,k
def rows(p):return list(csv.DictReader(p.read_text().splitlines(),delimiter='\t'))
def read(p):return p.read_text().strip()
def jd(p):return json.loads(p.read_text(),object_pairs_hook=acc.unique_fields)
def blob(data):return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest()
def snap(s):
    tree={}
    for line in git("ls-tree","-rz",s).split(b"\0")[:-1]:
        spec,path=line.decode().split("\t",1)
        mode,kind,oid=spec.split()
        assert kind=='blob' and mode in {'100644','100755'}
        tree[path]=oid
    return tree
def validate_snapshot():
    assert gt("rev-parse","HEAD")==F
    assert gt("rev-parse","refs/remotes/origin/evidence/p6")==S
    assert gt("rev-parse","refs/remotes/origin/main")==M
    assert gt("rev-parse","--is-shallow-repository")=="false"
    assert not gt('status','--porcelain','--untracked-files=all')
    print("source",F,"base",M,"evidence",S,"tree",gt("rev-parse",S+"^{tree}"))
    assert listing_cache[E]==set(top)|{"SHA256SUMS"}
    hashes(E,top)
    assert {p:blob((E/p).read_bytes()) for p in listing_cache[E]}==snap(S)
    print("manifest",sha((E/'SHA256SUMS').read_bytes()),len(top),"unique files + itself, all Git blobs match")
    history=gt("rev-list","--reverse",S).splitlines()
    assert len(history)==3
    old={}
    for rev in history:
        files=snap(rev)
        assert all(files[k]==v for k,v in old.items())
        old={k:v for k,v in files.items() if k not in {"README.md","SHA256SUMS"}}
        m=data(rev,"SHA256SUMS").decode().splitlines()
        assert len(m)==len(files)-1
        assert {p.removeprefix('./'):v for v,p in (r.split('  ',1) for r in m)}=={p:top.get(p) if p!='README.md' else sha(data(rev,p)) for p in files if p!='SHA256SUMS'}
        print("evidence history",rev,len(files),"entries, existing non-index blobs unchanged")
    for file in ["acceptance","pr_certificate","ci_scope","package_evidence","check_contribution"]:
        p=f"scripts/{file}.py"
        assert all(data(v,p)==(C/p).read_bytes() for v in V)
    print("identical Git bytes across all 4 revisions and current checkout for 5 policy scripts")
listing_cache={E:listing(E)}
top=manifest(E/'SHA256SUMS')
validate_snapshot()
sys.path.insert(0,str(C/'scripts'))
import acceptance as acc,pr_certificate as pr,check_contribution as cc
locks=manifest(E/F/'checks/locks.sha256')
assert locks==manifest(E/B/'checks/locks.sha256')
assert all(sha(data(v,n))==s for v in V for n,s in locks.items())
deps=json.loads(data(F,'lake-manifest.json'))['packages']
gpins={p['name'].strip('«»'):p['rev'] for p in deps if p['type']=='git'}
assert len(gpins)==16 and len(deps)==18
print('locks',len(locks),'files match each revision,',len(gpins),'Git packages and 2 path dependencies')
def starter(d,v,record):
    static=jd(d/'starter-checks.json')
    assert all(record[k]==value for k,value in static.items())
    raw=(d/'starter.log').read_bytes()
    assert sha(raw)==record["log_sha256"]
    log=raw.decode()
    assert log.startswith(f'package examples/starter\nrevision {v}\n')
    labels=re.findall(r'^\[(.+)\] \$ (.+)$',log,re.M)
    test,ax=[record[k]['command'].split(" < ")[0] for k in ('tests','axioms')]
    client,light=record['client']['command'].removesuffix(')').split(' && (cd ../.. && ')
    wd='examples/starter'
    assert labels==[(wd,c) for c in ['lean --version','lake --version',record['build']['command'],test,client]]+[('.',light),(wd,ax)]
    assert re.findall(r'^exit (.+)$',log,re.M)==['0']*7
    assert re.findall(r'BEGIN STDIN\n(.*?)END STDIN',log,re.S)==[(d/f'starter-{k}.lean').read_text() for k in ('tests','axioms')]
    src=data(v,'examples/starter/GeometryStarter.lean').decode()
    assert (d/'starter-axioms.lean').read_text().startswith(src.replace('example {','theorem starterWeightProbe {').replace('import LeanGeometry','import Mathlib.Util.AssertNoSorry\nimport LeanGeometry'))
    results=re.findall(r'depends on axioms: \[([^\]]+)\]',log)
    assert len(results)==2 and all(sorted(x.split(', '))==record['axioms']['used'] for x in results)
    assert dict(l.split() for l in (d/'starter-setup.log').read_text().splitlines())==gpins
    print('Starter',v[:7],sha(raw),'log, 7 commands and exits, 2 stdin sources, 2 axiom lists, 16 recorded pins OK')
def failures(fn):
    try:fn()
    except ValueError as e:return str(e)
    raise AssertionError("expected rejection")
def scopes(ref,v):
    return pr.required_scopes([dict(filename=n,status='modified') for n in gt('diff','--name-only','--no-renames',ref,v).splitlines()])
def audit(tmp):
    with zipfile.ZipFile(E/Z/'P6-accept-sources.zip') as z:
        assert z.testzip() is None and len(set(z.namelist()))==len(z.namelist())==254
        assert all(p.startswith('P6-accept/') and '..' not in Path(p).parts and not p.startswith('/') for p in z.namelist())
        z.extractall(tmp)
    older=tmp/'P6-accept'
    oldman=manifest(older/'SHA256SUMS')
    listing_cache[older]=listing(older)
    lost='math-compat/brakke-flow.tex'
    assert listing_cache[older]==set(oldman)-{lost}|{'SHA256SUMS'}
    hashes(older,{k:v for k,v in oldman.items() if k!=lost})
    result=sp.check_output(['sha256sum','--ignore-missing','-c','SHA256SUMS'],cwd=older,text=True)
    assert result.count(': OK\n')==253
    print('ZIP: 254 entries, 253 verified, missing only',lost,oldman[lost])
    dirs={v:E/v for v in V}|{Z:older}
    org=rows(older/'baseline-claims.tsv')
    original={r['name']:(r['owner'],r['kind']) for r in org}
    assert len(original)==len(org)==101
    source={r['revision'] for r in org}
    assert len(source)==1 and gt("merge-base",next(iter(source)),Z)==next(iter(source))
    print('original baseline',next(iter(source)),len(original),'names')
    for v in [A,B,F]:
        tab=rows(E/v/'scope.tsv')
        assert len(tab)==101 and {r['declaration']:(r['module'],r['kind']) for r in tab}==original
    inventory=rows(older/'coverage.tsv')
    assert len(inventory)==106 and {r['name'] for r in inventory if r['scope']=='branch inventory'}==set(original)
    assert all(r['revision']==Z for r in inventory)
    def oldkey(r):return (r['public_import']+'::' if not r['defining_module'].startswith("LeanGeometry.") else '')+r['name']
    inv={oldkey(r):r for r in inventory}
    extra={r['claim']:r for r in rows(E/F/'extra.tsv')}
    assert set(inv)-set(original)==set(extra) and len(extra)==5
    for row in rows(E/B/'history/extra.tsv'):
        key=row['claim']
        for field in ['owner','via']:assert row[field]==extra[key][field]
        assert row['owner']==inv[key]['defining_module'] and row['via']==inv[key]['public_import']
        assert inv[key]['certificate']==f"certificates/{row['0a5a969 certificate']}.md"
    assert {r['name']:r['defining_module'] for r in inventory if r['scope']=='branch inventory'}=={k:v[0] for k,v in original.items()}
    catalog={r['declaration']:r for r in rows(E/F/'scope.tsv')}
    print("original names, kinds, owners all stable through four scope records",dict(Counter(r['group'] for r in catalog.values())))
    paths=[]
    checked=[]
    for i,v in enumerate(V):
        d=dirs[v]
        assert read(d/'final-head')==v and read(d/'base')==M and gt('merge-base',M,v)==M
        assert not i or read(d/'start')==V[i-1] and gt('merge-base',V[i-1],v)==V[i-1]
        diff=git('diff','--name-status','--no-renames',M,v)
        assert diff==(d/('checks/diff.tsv' if i else 'branch-paths.tsv')).read_bytes()
        start=M if v in {Z,F} else V[i-1]
        req=scopes(start,v)
        assert scopes(M,v)=={'main','examples/starter'}
        prefix=d/'checks' if i else d
        raw_batch=(prefix/'batch.log').read_text()
        raw_replay=(prefix/'replay.log').read_text()
        assert f"Checking {v} against " in raw_replay and f'({start}).' in raw_replay
        assert 'Public clients reproduced the recorded types and axiom lists.' in raw_replay
        assert 'Checking lake build --wfail' in raw_batch and 'Checking lake test --wfail' in raw_batch
        assert not re.search('^error:',raw_batch,re.M)
        audit_line=re.findall(r'^Checked .* declarations .* Axioms .*$',raw_batch,re.M)
        assert len(audit_line)==1
        print('version',v,'full paths',len(diff.splitlines()),'replay base',start,'path requirements',sorted(req),audit_line[0])
        if v==Z:
            expected={k for k,r in inv.items() if r['certificate'].startswith('certificates/')}
        elif v==F:expected=set(inv)
        else:expected={k for k,r in catalog.items() if r['group'] in (['A'] if v==A else ['B','C'])}
        if v==F:assert (d/'claims.txt').read_text().splitlines()==sorted(expected)
        assert Counter(re.findall('^Claim: (.*)$',raw_replay,re.M))==Counter(expected)
        reviews={p:jd(p) for p in sorted((d/'reviews').glob('*.json'))}
        reports=sorted((d/'certificates').glob('*.md'),key=lambda p:int(p.stem))
        assert len(reports)==len(reviews)==[6,3,9,26][i]
        probe='Checking lake env lean -DautoImplicit=false -DwarningAsError=true --stdin'
        assert raw_batch.count(probe)==raw_replay.count(probe)==len(reports)
        if v in {Z,F}:reports.append(d/'starter-report.md')
        texts=list(map(read,reports))
        decoded=pr.check_coverage(req,sorted(expected),texts,v)
        seen={}
        for p,record in zip(reports,decoded,strict=True):
            if 'package' in record:
                starter(d,v,record)
                continue
            assert read(p)==acc._report(record,audit_line[0],record['client_output']).strip()
            candidates=[(k,x) for k,x in reviews.items() if all(record[key]==val for key,val in x.items())]
            assert len(candidates)==1
            src,obj=candidates[0]
            assert obj['module']==record['module'] and obj['revision']==v
            if v==F:assert src.stem==p.stem.zfill(2)
            if v==B:assert src.stem==p.stem
            for k in pr.claim_keys(record):
                name=k.split('::')[-1]
                assert k not in seen
                seen[k]=p
                owner=record['owners'][name]
                assert inv[k]['defining_module']==owner
                if v==Z:
                    assert inv[k]['certificate']=='certificates/'+p.name and inv[k]['public_import']==record['module']
                elif k in extra:
                    assert p.stem==extra[k]['certificate'] and record['module']==extra[k]['via']
                else:
                    r=next(r for r in rows(d/'scope.tsv') if r['declaration']==k)
                    assert r['review_record']==f'{v}/certificates/{p.name}',(k,r)
                paths.append((v,k,owner,record['module'],src.name,p.name,sha(p.read_bytes()),sha(read(p).encode())))
        assert set(seen)==expected
        print('main scope',len(seen),'claims,',len(reviews),'reports with unique JSON correspondence, full original inventory missing',len(set(original)-expected))
        for j,r in enumerate(decoded):
            if 'package' in r:continue
            error=failures(lambda:pr.check_coverage(req,sorted(expected),texts[:j]+texts[j+1:],v))
            assert set(error.removeprefix('No current certificate for ').split(', '))==set(pr.claim_keys(r))
        if i<3:
            msg=failures(lambda:pr.check_coverage(req,sorted(original),texts,v))
            assert set(msg.removeprefix('No current certificate for ').split(', '))==set(original)-expected
            checked.extend(texts)
        else:
            for old in checked:
                assert 'revision' in failures(lambda:pr.check_coverage(req,sorted(expected),texts+[old],v)).lower()
            print('all 44 one-certificate omissions rejected for fixed scope and 19 mixed-version records rejected at final head')
    with (OUT/'record-map.tsv').open('w') as f:
        csv.writer(f,delimiter='\t',lineterminator='\n').writerows([('revision','claim','owner','public_import','review_file','certificate_file','file_sha256','normalized_PR_sha256'),*paths])
with tempfile.TemporaryDirectory(dir=OUT,prefix="non ASCII 档案 ") as tmp:
    audit(Path(tmp))
def history():
    h=E/B/'history'
    catalog={r['module'].replace('.','/')+'.lean' for r in rows(E/F/'scope.tsv')}
    external={r['path'] for r in rows(h/'files.tsv')}
    assert len(catalog)==24 and len(external)==32 and not external&catalog
    assert external==set((E/B/'outside-inventory.txt').read_text().splitlines())==set((E/A/'outside-inventory.txt').read_text().splitlines())
    for v in V:
        names=set(gt('diff','--name-only','--no-renames',M,v).splitlines())
        assert 'LeanGeometry.lean' in names and {n for n in names if n.startswith("LeanGeometry/")}==catalog|external
    assert git("diff","--name-only",B,F)==(E/F/'checks/changes.txt').read_bytes()
    assert not gt('diff','--name-only',B,F,'--','LeanGeometry','LeanGeometry.lean',*locks)
    print('main files',len(catalog),'+',len(external),'+ root in every version. Last 5 changes leave root, library tree and pins unchanged')
    results=[]
    for variant in ['public','full']:
        t=[line.split('\t') for line in (h/(variant+'.tsv')).read_text().splitlines() if not line.startswith('module\t')]
        assert len(t)==len({r[1] for r in t})==123 and all(r[6]=='same' for r in t)
        assert Counter(r[0] for r in t)==dict(exact=72,alpha=51)
        assert sum(r[3]!=r[4] for r in t)==51
        results.append({r[1]:r[3:5] for r in t})
        print(variant,'history table 123 names, 51 provider changes, 72 exact + 51 alpha types. Bodies',dict(Counter(r[5] for r in t)))
    assert results[0]==results[1]
    assert [r[1] for r in t if r[5]=='CHECK']==['LeanGeometry.Huisken1990.classicalMaterialCover']
    assert read(h/'cover.log').count('type true  value true')==5
    legacy={(h/f'legacy-{n}.log').read_bytes() for n in ('before','after','root')}
    assert len(legacy)==1 and legacy.pop().count(b'depends on axioms')==17
    print('classicalMaterialCover check plus 4 helper comparisons recorded true. 17 historical axiom queries agree in all 3 logs')
    for v,n,filename in [(A,9,'local-cold.log'),(B,51,'local-cold.log'),(F,117,'recover.log')]:
        log=read(E/v/'checks'/filename)
        paths=re.findall(r'^[0-9a-f]{64}  \.lake/build/lib/lean/(.+)$',log,re.M)
        assert len(set(paths))==len(paths)==n
        if v==F:
            modules=read(E/F/'checks/targets').splitlines()
            assert set(paths)=={m.replace('.','/')+'.'+e for m in modules for e in ['olean','olean.private','olean.server']}
        print(v[:7],filename,len(paths),'distinct .olean family hashes logged, binaries not part of evidence')
    papers='papers/Tosatti-KAWA'
    for folder,prefix,logfile in [(papers,'','papers.log'),(papers+'/QinBridge','qin-','qin-retry.log')]:
        log=read(E/F/'checks'/logfile)
        assert log.splitlines()[0]==F
        for p in ['lean-toolchain','lakefile.toml','lake-manifest.json']:
            assert sha(data(F,folder+'/'+p))+'  '+p in log
        for table in ['axioms.tsv','edges.tsv']:
            assert sha(data(F,papers+'/docs/'+prefix+table))+'  .lake/audit/'+table in log
        if prefix:
            lock=next(x for x in json.loads(data(F,folder+'/lake-manifest.json'))['packages'] if x['name']=='DifferentialGeometry')
            assert log.count('verified DifferentialGeometry '+lock['rev'])==2 and 'QinBridge compared' in log
        else:
            assert 'error: target is out-of-date and needs to be rebuilt' in log
        print(logfile,re.findall('^.+ declarations in .*$',log,re.M),'3 inputs and 2 output tables match, child failure and retry retained')
    for logname in ['second-look.log','cold-classify.log','resume.log']:
        log=read(E/F/'checks'/logname)
        counts=Counter()
        for digest,p in re.findall(r'^([0-9a-f]{64})  (.*)$',log,re.M):
            if p.startswith('.lake/'):
                counts['external unresolved']+=1
            elif p.startswith('/'):
                local=Path(*Path(p).parts[-2:])
                assert sha((E/F/local).read_bytes())==digest,local
                counts['evidence']+=1
            else:
                assert sha(data(F,p))==digest
                counts['code']+=1
        print(logname,'logged file hashes',dict(counts))
    resumed=E/F/'resumed'
    sub=manifest(resumed/'inputs.sha256')
    key=sha((resumed/'inputs.sha256').read_bytes())
    assert len(sub)==187 and key in read(resumed/'replay.sh') and key in read(E/F/'checks/resume.log')
    for k,digest in sub.items():
        assert k.startswith(F+'/') and sha((resumed/'initial-readme.txt' if k==F+'/README.md' else E/k).read_bytes())==digest
    for p,digest in manifest(resumed/'client.sha256').items():
        assert sha((resumed/p).read_bytes())==digest
    print('handoff',key,'187/187 archived inputs (README restored from preserved original) + 5/5 client records')
    path=E/'research/upgrade/paperlib'
    merged=jd(path/'merged.json')
    assert len(merged['modules'])==48 and merged['base']==gpins['FormalPapers']
    old={p for p,v in merged['modules'].items() if v['source']==merged['base']}
    assert old==set(read(path/'only-missing.txt').splitlines()) and len(old)==12
    assert sum(v['source']==merged['rev'] for v in merged['modules'].values())==36
    print('research PaperLib input manifest consistent: 36 newer, 12 older. External sources not checked')
    for p in sorted(path.parent.glob('*.patch')):
        git('apply','--check',str(p))
        print(p.name,'git apply --check succeeds at',F)
history()
def perturb(tmp):
    print('NEGATIVE CHECKS. No Lean, no network. Temporary root contains spaces and Chinese text.')
    e=tmp/'复核 evidence'
    shutil.copytree(E,e)
    def integrity():
        return sp.run(['sha256sum','--quiet','-c','SHA256SUMS'],cwd=e,capture_output=True).returncode
    def same():
        return {p:blob((e/p).read_bytes()) for p in listing(e)}==snap(S)
    assert integrity()==0 and same()
    d=e/F
    names=read(d/'claims.txt').splitlines()
    r=sorted((d/'certificates').glob('*.md'))+[d/'starter-report.md']
    def local(files=r,claims=names,log=None):
        cmd=['python3','-B','scripts/check_contribution.py','--base',M]
        for f in files:cmd+=['--report',str(f)]
        for n in claims:cmd+=['--expect',n]
        if log!=False:cmd+=['--log',str(log or d/'starter.log')]
        p=sp.run(cmd,text=True,capture_output=True,cwd=C)
        if p.returncode:assert p.returncode==1 and p.stderr
        else:assert 'Client output not replayed' in p.stdout
        return p.stderr.strip()
    assert not local()
    print('final version unmodified: SHA, Git inventory and check_contribution without --replay pass after relocation')
    assert 'Missing current evidence for examples/starter' in local(r[:-1])
    assert 'Missing or mismatched --log' in local(log=False)
    print('missing Starter report or log both rejected')
    original=(d/'starter.log').read_bytes()
    report=(d/'starter-report.md').read_bytes()
    damaged=original.replace(b'exit 0',b'exit 1',1)
    (d/'starter.log').write_bytes(damaged)
    assert 'Missing or mismatched --log' in local() and integrity() and not same()
    print('one Starter exit code changed: local log digest rejects and SHA fails')
    (d/'starter-report.md').write_bytes(report.replace(sha(original).encode(),sha(damaged).encode()))
    assert not local() and integrity() and not same()
    print('matching report digest changed too: local format passes, original SHA and trusted Git reject. Log analysis and original review required')
    (d/'starter.log').write_bytes(original)
    (d/'starter-report.md').write_bytes(report)
    assert integrity()==0 and same()
    q=d/'checks/batch.log'
    q.rename(tmp/'hidden batch')
    assert not local() and integrity() and not same()
    print('deleted shared batch log: local format passes, SHA and Git reject')
    idx=e/'SHA256SUMS'
    idx.write_text(''.join(s for s in idx.read_text().splitlines(keepends=True) if not s.endswith('/'+F+'/checks/batch.log\n')))
    assert integrity()==0 and not same()
    print('deleted matching manifest row too: sha256sum -c passes, trusted Git rejects')
    shutil.copyfile(E/'SHA256SUMS',idx)
    (tmp/'hidden batch').rename(q)
    assert integrity()==0 and same()
    extra=d/'certificates/27.md'
    shutil.copyfile(d/'certificates/26.md',extra)
    assert integrity()==0 and not same() and not local(r+[extra])
    print('extra duplicate certificate: sha256sum and coverage pass, trusted Git inventory rejects; fresh empty extraction avoids stale globs')
    extra.rename(tmp/'hidden duplicate')
    assert integrity()==0 and same()
    # Test the boundary between structural validation, actual client matching, and the audit line.
    p=d/'certificates/1.md'
    pristine=p.read_text()
    orig=acc.parse_certificate(pristine,F)
    for label,replacement,equal in [
        ('audit quantity',pristine.replace('Checked 23914 declarations','Checked 23915 declarations',1),True),
        ('printed type',pristine.replace('Set E → MeasureTheory.Measure','Set E → Set E → MeasureTheory.Measure',1),False),
        ('review text',pristine.replace('I reconstructed','We reconstructed',1),True)]:
        assert replacement!=pristine
        p.write_text(replacement)
        assert not local() and integrity() and not same()
        other=acc.parse_certificate(replacement,F)
        assert (other['client_output']==orig['client_output'])==equal
        print(f'altered {label}: local format passes, trusted SHA rejects, client output identical={equal}')
    p.write_text(pristine)
    bad_name='LeanGeometry.GMT::CovariantDerivative.trivial'
    assert bad_name in local(claims=names+[bad_name])
    print('incorrect advertised upstream entry rejected')
    covered=set(pr.claim_keys(orig))
    p.rename(tmp/'hidden cert')
    assert 'No current certificate' in local([f for f in r if f!=p])
    assert not local([f for f in r if f!=p],[n for n in names if n not in covered]) and integrity()
    print('final certificate 1 removed: fixed 106 claims reject, reducing claims to 100 passes local coverage but SHA rejects')
    (tmp/'hidden cert').rename(p)
    assert integrity()==0 and same()
    for v in [A,B]:
        base=read(e/v/'start')
        req=scopes(base,v)
        def prep():
            # Exact argument generation excerpt from historical replay.sh. No git ref changes.
            lines=(e/v/'replay.sh').read_text().splitlines()
            arglines=[line for line in lines if line.startswith(('args=','for f in','while read'))]
            assert len(arglines)==3
            cmd='\n'.join(['set -euo pipefail','d=$1',*arglines,'printf "%s\\0" "${args[@]}"'])
            res=sp.run(['bash','-c',cmd,'offline',str(e/v)],capture_output=True,text=True,check=True)
            args=res.stdout.split('\0')[:-1]
            assert args[:2]==['--base',base]
            names=[n for f,n in zip(args[::2],args[1::2]) if f=='--expect']
            reports=[read(Path(n)) for f,n in zip(args[::2],args[1::2]) if f=='--report']
            return names,reports,res.stderr
        expect,reports,stderr=prep()
        assert not stderr and set(expect)=={r['declaration'] for r in rows(e/v/'scope.tsv') if r['review_record'].startswith(v+'/')}
        pr.check_coverage(req,expect,reports,v)
        review=e/v/('reviews/variation.json' if v==A else 'reviews/9.json')
        cert=e/v/('certificates/1.md' if v==A else 'certificates/9.md')
        review.rename(tmp/'hidden review')
        cert.rename(tmp/'hidden cert')
        reduced,partial,stderr=prep()
        assert not stderr and integrity() and not same()
        assert 'No current certificate' in failures(lambda:pr.check_coverage(req,expect,partial,v))
        pr.check_coverage(req,reduced,partial,v)
        print(v[:7],f'paired review and cert deletion: {len(expect)} -> {len(reduced)}, archived argument coverage passes, fixed scope + SHA reject')
        review.write_text('{BROKEN')
        reduced,partial,stderr=prep()
        assert stderr and reduced
        pr.check_coverage(req,reduced,partial,v)
        print(v[:7],f'invalid last JSON: jq emitted stderr but Bash argument collection succeeded with {len(reduced)} claims, fixed scope + SHA reject')
        (tmp/'hidden review').replace(review)
        (tmp/'hidden cert').rename(cert)
        assert integrity()==0 and same()
    assert not gt('status','--porcelain','--untracked-files=all')
    print('All tests used copies or in-memory records. Clean source checkout retained.')
with tempfile.TemporaryDirectory(dir=OUT,prefix='归档 replay ') as tmp:
    perturb(Path(tmp))
def portability():
    import ast
    from urllib.parse import urlsplit
    docs,links,pys,bashes=0,0,0,0
    for p in sorted(E.rglob('*')):
        if p.suffix=='.sh':
            sp.run(['bash','-n',p],check=True)
            bashes+=1
        if p.suffix=='.py':
            ast.parse(p.read_text())
            pys+=1
        if p.suffix!='.md':continue
        docs+=1
        for u in re.findall(r'(?<!\!)\[[^\]]+\]\(([^()\s]+)\)',p.read_text()):
            url=urlsplit(u)
            if url.scheme or not url.path:continue
            target=(p.parent/url.path).resolve()
            assert target.is_relative_to(E) and target.exists(),(p,u)
            links+=1
    print('outer evidence syntax:',pys,'Python and',bashes,'Bash files.',links,'local Markdown destinations in',docs,'files exist (anchors not tested)')
    origs=[p.read_bytes() for p in (E/F).glob('*/final/*.json')]
    assert len(origs)==8 and sorted(origs)==sorted((E/F/'reviews'/f'{i:02}.json').read_bytes() for i in range(1,9))
    with zipfile.ZipFile(E/Z/'P6-accept-sources.zip') as z:
        clients={(n[10:].replace('/','-') if not n.endswith('starter-independent/client.lean') else 'starter.lean'):z.read(n) for n in z.namelist() if n.endswith('.lean')}
        retained=[p for p in (E/F/'reuse-early/clients').glob('*.lean') if p.name in clients and clients[p.name]==p.read_bytes()]
        assert len(retained)==7
        prev=[json.loads(z.read(n)) for n in z.namelist() if n.startswith('P6-accept/reviews/')]
    print('8/8 duplicate reviewer originals identical. 7/7 historical clients unchanged in reuse-early')
    gmt="6d830a85434f518f8bd2530f71eeeea850a550eb"
    valid=set(gpins.values()) | set(V) | {gmt}
    for v in V:
        assert gmt.encode() in data(v,'papers/GMT-stack/README.md')
        reviews=prev if v==Z else [jd(p) for p in sorted((E/v/'reviews').glob('*.json'))]
        for r in reviews:
            cited=re.findall(r"(?<![0-9a-f])([0-9a-f]{40})(?![0-9a-f])",r['source'])
            assert set(cited)<=valid and (cited or r['source'].startswith('P6-A requested GMT foundations.'))
    print('all full SHA references in review source fields map to recorded source heads, Git package pins or GMT-stack index. Two density records use the requested specification.')
    flat=E/'research/flat'
    rec=jd(flat/'flat.json')
    assert all(gpins[k]==v for k,v in rec['revs'].items())
    assert len(rec['additional'])==4
    assert [r['label'] for r in rec['calls'] if not (flat/(r['label']+'.log')).exists()]==['flat-deps']
    assert read(flat/'flat-negative.log').count('error:')==2
    print('flat.json records four calls and four extra files. flat-deps.log absent, command and rc=0 retained. Negative control has two explicit type errors.')
    for key in ['Starter','InitialGaussianPublic','GaussianDensityPublic','PaperLibImports']:
        assert all((E/v/'final-audit'/f'{key}.log').stat().st_size==0 for v in [A,B,F])
    print('empty individual logs include 4 quiet top-level tests per batch. Audit command logs retained. Starter package logs checked separately.')
portability()
