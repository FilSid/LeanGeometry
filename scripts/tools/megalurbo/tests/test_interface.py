"""Exercise the native declaration owner and reject unrecognized scripts."""
import os
from pathlib import Path
from runpy import run_path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
API = run_path(ROOT/'src/interface.py')
LEAN = Path(os.environ.get('ELAN_HOME', Path.home()/'.elan'))/'toolchains/leanprover--lean4---v4.36.0/bin/lean'


class InterfaceTests(unittest.TestCase):
    def test_stale_and_unresponsive_workers(self):
        for code, error in [
            ("""input(); print('["old", "result"]')""", OSError),
            ('import time; time.sleep(5)', TimeoutError),
        ]:
            with subprocess.Popen([sys.executable, '-I', '-c', code], bufsize=0,
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
                try:
                    with self.assertRaises(error):
                        API['query'](proc, 'Std', 'x'*200000, '', timeout=1)
                finally:
                    if proc.poll() is None:
                        proc.kill()

    def test_unknown_scripts_and_invalid_modules_stay_out(self):
        self.assertIsNone(API['program'](b'module\nimport Demo.X\nmeta import Lean\n#check Nat', 'Demo.X'))
        for module in ('', 'Demo..X', '../Foo', 'Std\n#check Nat'):
            self.assertIsNone(API['native'](module))
            self.assertIsNone(API['program'](b'', module))

    def setup_owner(self, script):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.lib = self.root/'.lake/build/lib/lean'
        self.env = dict(LEAN_PATH=str(self.lib), HOME=str(Path.home()), LANG='en_US.UTF-8')
        owner = self.root/'owner'
        owner.mkdir()
        self.start = lambda: API['start'](LEAN, script, owner, cwd=self.root, env=self.env)

    def test_native_resets_state_and_excludes_helper_imports(self):
        self.setup_owner(API['native']('Std'))
        with self.start() as p:
            def query(name, module='Std', client=''):
                return API['query'](p, module, name, client)
            self.assertEqual(query('Nat.add'), 'Nat.add : Nat → Nat → Nat\n'.encode())
            self.assertIn('  fst : α\n  snd : β\n'.encode(), query('Prod'))
            self.assertIsNone(query('Lean.Meta.whnf'))
            self.assertIsNone(query('Megalurbo.Interface.dispatch'))
            self.assertIsNone(query('Nat.add', 'Init'))
            self.assertIsNone(query('Nat.add', client='DemoTests.Example'))
            self.assertIsNone(query('not.a.name'))
            self.assertEqual(query('Nat.add'), 'Nat.add : Nat → Nat → Nat\n'.encode())
            p.stdin.close()
            self.assertEqual(p.wait(timeout=5), 0)


if __name__ == '__main__':
    unittest.main()
