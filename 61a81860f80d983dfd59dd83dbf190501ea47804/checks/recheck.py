"""Check historical claims against archived reports with the new PR parser."""
from pathlib import Path
import sys
from scripts.pr_certificate import check_coverage, claim_keys
head = 'bd30a18bb0b18f50246950ae7875d183c7bd6527'
formal = Path(sys.argv[1]) / head / 'formal'
claims = (formal / 'claims66.txt').read_text().splitlines()
reports = [(formal / 'certificates' / f'{i}.md').read_text().strip() for i in range(1, 28)]
reports.append((formal / 'starter' / 'starter-report.md').read_text().strip())
records = check_coverage({'main', 'examples/starter'}, claims, reports, head)
covered = [key for report in records[:-1] for key in claim_keys(report)]
assert len(claims) == len(set(claims)) == 107
assert len(covered) == len(set(covered)) == 107
assert set(covered) == set(claims)
assert sum('::' in key for key in covered) == 4
print(f'{head} PASS. 27 certificates, 103 local targets, 4 upstream uses and Starter.')

# Compare the new checkout's public API. Never carry old review verdicts forward.
import subprocess
from difflib import unified_diff
from scripts import acceptance
failures = 0
for i, review in enumerate(records[:-1], 1):
    acceptance.validate(review)
    source = acceptance.public_client(review['module'], review['declarations'], review['providers'])
    run = subprocess.run(['lean', '-j1', '-DautoImplicit=false', '-DwarningAsError=true', '--stdin'],
                         text=True, input=source, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    expected, actual = review['client_output'], run.stdout.strip()
    if run.returncode or actual != expected:
        failures += 1
        print('DIFF', i, review['module'])
        print('\n'.join(unified_diff(expected.splitlines(), actual.splitlines(), n=1)), flush=True)
    else:
        print('PASS', i, review['module'], len(review['declarations']), flush=True)
assert not failures
