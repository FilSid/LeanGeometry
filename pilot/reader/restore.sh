#!/usr/bin/env bash
# Run in this script's directory. Inputs: ../recovered and ../snapshot, or specify both paths.
set -euo pipefail
R=$(realpath "${1:-../recovered}")
E=$(realpath "${2:-../snapshot}")
t=$(mktemp -d "$PWD/restore.XXXXXX")
echo "Restoring into $t"
cd "$t"
mkdir tmp home
export HOME="$PWD/home" TMPDIR="$PWD/tmp" GIT_CONFIG_NOSYSTEM=1 PYTHONDONTWRITEBYTECODE=1 LC_ALL=C.UTF-8 TZ=UTC
set -x
date -u +%FT%TZ
python3 --version
jq --version
git --version
m=2b22c85444be823e052204b37bd1d9298de13c69
s=f919e7f61f1fae4f7d07147ffc618a57dd9202ae
e=b69f52c3292e2a958bca31bde1a04c6713e31c1b
h=2173b9e75bf482a6f8d441514309a97cc5674baa
a=6f00d7545ccb92cb8e6bdca5033fa4c3c9674d12
c=5add7ee93f56201e39d7fdb7827ec9896fe3961b
test "$(git -C "$R" rev-parse refs/remotes/origin/main)" = "$m"
test "$(git -C "$R" rev-parse refs/remotes/origin/evidence/p6)" = "$a"
test "$(git -C "$R" rev-parse refs/remotes/origin/refactor/architecture-and-workflow)" = "$h"
# Import only the three named refs, into a fresh repo, so no remote or original ref is changed.
git init -q code
git -C code fetch -q --no-tags "$R" refs/remotes/origin/main:refs/remotes/origin/main refs/remotes/origin/evidence/p6:refs/heads/evidence/p6 refs/remotes/origin/refactor/architecture-and-workflow:refs/heads/refactor/architecture-and-workflow
git -C code fsck --full --strict --no-dangling
test ! -e code/.git/objects/info/alternates
git -C code show-ref
test "$(git -C code rev-parse refs/remotes/origin/main)" = "$m"
test "$(git -C code rev-parse evidence/p6)" = "$a"
test "$(git -C code rev-parse refactor/architecture-and-workflow)" = "$h"
test "$(git -C code rev-parse "$a^")" = "$e"
git -C code merge-base --is-ancestor "$m" "$s"
git -C code merge-base --is-ancestor "$s" "$h"
git -C code checkout -q --detach "$s"
git -C code update-ref refs/remotes/origin/evidence/p6 "$e"
mkdir evidence all
git -C code archive "$e" | tar -xC evidence
git -C code archive evidence/p6 | tar -xC all
(cd evidence && sha256sum --quiet -c SHA256SUMS)
(cd all && sha256sum --quiet -c SHA256SUMS)
sha256sum {evidence,all}/SHA256SUMS
diff -qr --no-dereference all "$E"
python3 -B - "$a" "$h" <<'PY'
import hashlib, subprocess, pathlib, sys
a,h=sys.argv[1:]
p=pathlib.Path('all')
paths={str(f.relative_to(p)) for f in p.rglob('*') if f.is_file()}
assert not any(f.is_symlink() for f in p.rglob('*'))
listed=[s.split('  ./',1)[1] for s in (p/'SHA256SUMS').read_text().splitlines()]
assert len(listed)==len(set(listed)) and set(listed)==paths-{'SHA256SUMS'}
def tree(rev):
    records={}
    for entry in subprocess.check_output(['git','-C','code','ls-tree','-rz',rev]).decode().split('\0')[:-1]:
        meta,name=entry.split('\t',1)
        mode,kind,oid=meta.split()
        assert mode in ('100644','100755') and kind=='blob'
        records[name]=(oid,mode=='100755')
    return records
old=tree(a+'^')
new=tree(a)
assert set(new)==paths
for name,(oid,x) in new.items():
    f=p/name
    b=f.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==oid
    assert bool(f.stat().st_mode & 0o111)==x
for name in set(old)-{'SHA256SUMS','README.md'}:assert new[name]==old[name]
assert all(key.startswith(h+'/') for key in set(new)-set(old))
print('Git tree, file list, modes and blobs match',len(paths),'files,',len(set(new)-set(old)),'new files,',len(old)-2,'retained non-index files unchanged')
PY
(cd code && python3 -B scripts/check_dependency_lock.py)
cp -R "all/$h/review" .
date -u +%FT%TZ
python3 -B review/ev/audit.py >observed
cmp observed "all/$h/review/ev/audit.log"
cmp review/ev/record-map.tsv "all/$h/review/ev/record-map.tsv"
wc -l review/ev/record-map.tsv
sha256sum observed review/ev/record-map.tsv
cat observed
date -u +%FT%TZ
b=all/$h/handoff/checkpoint.bundle
test "$(cat "all/$h/handoff/rev")" = "$c"
echo "edd605223c29c855c29b2bcb3fddf427ac7fec6f0b6b19169075a37cc13a1fbb  $b" | sha256sum -c -
git clone -q -c advice.detachedHead=false "$b" checkpoint
test "$(git -C checkpoint rev-parse HEAD)" = "$c"
git -C checkpoint fsck --full --strict
cmp checkpoint/RESUME.md "all/$h/handoff/receive/RESUME.md"
cmp checkpoint/SliceRectifiability.lean "all/$h/slice/SliceRectifiability.lean"
mkdir handoff
cp "$b" handoff/
git clone -q -c advice.detachedHead=false "$b" handoff/receive
W="$t" bash "all/$h/checkpoint-negative.sh"
git -C code checkout -q --detach "$h"
cmp code/test/LeanGeometryTests/SliceRectifiability.lean "all/$h/clients/Integrated.lean"
git -C code diff --check "$s" "$h"
git -C code diff --exit-code "$s" "$h" -- LeanGeometry LeanGeometry.lean lean-toolchain lake-manifest.json lakefile.toml docs/upstreams.json
(cd code && python3 -B scripts/check_dependency_lock.py && python3 -B .agents/scripts/verify_repository.py)
(cd code && python3 -B "../all/$h/fresh/links.py") >links
cmp links "all/$h/logs/linkcheck"
tail -1 links
python3 -B - "$h" <<'PY'
import pathlib,sys,json
p=pathlib.Path('all')/sys.argv[1]
prefix=pathlib.Path('checkpoint/SliceRectifiability.lean').read_text()
expanded=(p/'clients/Integrated.lean').read_text()
additions=(p/'handoff/new/AmbientSlicePlane.lean').read_text()
start=prefix.index('import Mathlib.Analysis.Calculus.ContDiff.RCLike')
other=additions.index('/-- An off-image value')
assert prefix[start:] in expanded and expanded.endswith(additions[other:])
assert "import all LeanGeometryTests.FixedTimeSlice" in expanded
assert "import LeanGeometryTests.SliceRectifiability" in pathlib.Path('code/test/LeanGeometryTests.lean').read_text()
print('Integrated client retains prefix from shared imports onward and ambient proof from first lemma onward, registered in test driver')
deps=json.loads(pathlib.Path('code/lake-manifest.json').read_text())['packages']
pins={x['name'].strip('«»'):x['rev'] for x in deps if x['type']=='git' and x['name']!='FormalPapers'}
listed={line.split()[0]:line.split()[2] for line in (p/'logs/git-pins').read_text().splitlines()}
assert len(listed)==15 and pins==listed
for n in [9,10,20,23]:
    assert (p/f'logs/Cert{n}.lean.out').read_bytes()==(p/f'clients/Cert{n}.out').read_bytes()
print('15 archived git pin entries match manifest, four archived client outputs match')
PY
test -z "$(git -C code status --porcelain)"
date -u +%FT%TZ
echo 'STATIC RECOVERY PASSED'
