"""Repeat compilation of the same proofs with the relevant public imports."""
from pathlib import Path
import os
import subprocess
import sys
import time

here = Path(__file__).resolve().parent
paths = {k: Path(arg).read_text().strip() for k, arg in zip(('old','new'), sys.argv[1:], strict=True)}
cases = {
    'subset': ('public import LeanGeometry.GMT.Rectifiable.Surface\n'
               'import LeanGeometry.GMT.Rectifiable.SurfacePatches',
               'public import LeanGeometry.Ilmanen1995.StrongTangentProjectionPatches'),
    'bridge': ('public import LeanGeometry.GMT.Varifold.SurfaceVariation',
               'public import LeanGeometry.Ilmanen1995.StaticShrinkerSpatialTangents'),
}
print('task\tsource\titeration\telapsed_seconds', flush=True)
for task, (now, was) in cases.items():
    source = (here / (task + '-trial') / 'Trial.lean').read_text()
    assert source.count(now) == 1
    inputs = {'old': source.replace(now, was), 'new': source}
    for i, tag in enumerate(('old', 'new', 'new', 'old', 'new', 'old', 'old', 'new'), 1):
        start = time.monotonic()
        proc = subprocess.run(['lean', '-j1', '-DautoImplicit=false', '-DwarningAsError=true', '--stdin'],
                              input=inputs[tag], text=True, capture_output=True,
                              env=dict(os.environ, LEAN_PATH=paths[tag]))
        elapsed = time.monotonic() - start
        if proc.returncode:
            print(proc.stdout, proc.stderr, file=sys.stderr)
            proc.check_returncode()
        print(f'{task}\t{tag}\t{i}\t{elapsed:.3f}', flush=True)
