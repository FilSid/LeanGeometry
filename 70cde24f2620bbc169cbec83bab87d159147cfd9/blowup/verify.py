"""Validate the three independent B review records and compare with the reviewed list."""
import csv
import json
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
repo = here.parents[1] / 'LeanGeometry'
sys.path.insert(0, str(repo / 'scripts'))
import acceptance

revision = '70cde24f2620bbc169cbec83bab87d159147cfd9'
baseline = '264de5e3c42f1ccb393d8792227fb0087e05295c'
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip()==revision
assert subprocess.check_output(['git','status','--porcelain'],cwd=repo,text=True)==''
log = (here/'final.log').read_text()
assert log.endswith(revision + ' final recheck passed\n') and log.count('exit 0') == 11
assert not any(label in log for label in ('error:', 'warning:', 'sorryAx'))
expected = sorted((r['module'],r['declaration']) for r in csv.DictReader(
    (here.parent/'scope.tsv').open(), delimiter='\t') if r['group']=='B')
rows=[]
for path in sorted((here/'final').glob('*.json')):
    data=json.loads(path.read_text())
    assert data['revision']==revision and baseline in data['comparison']
    acceptance._validate_main_review(data)
    for n in data['declarations']:
        assert '@'+n+' :' in log and "'"+n+"' depends on axioms:" in log
        rows.append((data['module'],n))
    print(path.name, data['revision'], len(data['declarations']), data['verdict'])
assert len(rows)==10 and sorted(rows)==expected
print('11 strict runs, 3 independent mathematical reviews, 10 declarations checked against scope B')
