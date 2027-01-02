"""Offline end-to-end tests for the foreground owner with saved Lean files."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import json
import os
from pathlib import Path
import select
import subprocess as sp
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
BIN = Path(os.environ.get('CARGO_TARGET_DIR', ROOT/'target')).resolve()/'release/megalurbo'
ELAN = Path(os.environ.get('ELAN_HOME', Path.home()/'.elan')).resolve()
TOOLS = ELAN/'toolchains/leanprover--lean4---v4.36.0/bin'
STRICT = ['-DautoImplicit=false', '-DwarningAsError=true']


class ContextTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not BIN.is_file():
            raise FileNotFoundError(f'{BIN} missing, run cargo build --release --offline --locked')

    @contextmanager
    def owner(self):
        if not self.root.exists():
            sp.run([BIN, 'scratch', self.root], env=self.env, check=True, timeout=60)
        with sp.Popen([BIN, 'serve'], cwd=self.root, env=self.env, stdout=sp.PIPE) as proc:
            try:
                self.assertTrue(select.select([proc.stdout], [], [], 60)[0], 'owner timed out')
                self.assertEqual(proc.stdout.readline().strip(), b'ready')
                yield
                sp.run([BIN, 'stop'], cwd=self.root, env=self.env, timeout=60, check=True)
                self.assertEqual(proc.wait(timeout=60), 0)
            finally:
                if proc.poll() is None:
                    proc.kill()

    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        base = Path(temp.name).resolve()
        self.root, self.lib = base/'view', base/'deps'
        self.lib.mkdir()
        self.env = dict(HOME=str(Path.home()), ELAN_HOME=str(ELAN), LANG='en_US.UTF-8',
                        PATH=f"{TOOLS}:{os.environ['PATH']}", LEAN_PATH=str(self.lib),
                        MEGALURBO_HOME=str(base/'state'))
        self.file = self.root/'C.lean'

    def build(self, value):
        (self.lib/'A.lean').write_text(f'def innerValue : Nat := {value}\n')
        (self.lib/'B.lean').write_text('import A\ndef outerValue := innerValue + 1\n')
        for module in ('A', 'B'):
            sp.run([TOOLS/'lean', '-o', module+'.olean', module+'.lean'], cwd=self.lib,
                   env=self.env, check=True, timeout=60)

    def inspect(self, command='preview', position=''):
        return json.loads(sp.check_output([BIN, command, self.file.name+position],
                                          cwd=self.root, env=self.env, timeout=120))

    def stale(self, **changes):
        p = sp.run([BIN, 'preview', self.file.name], cwd=self.root, env=dict(self.env, **changes),
                   capture_output=True, timeout=60)
        self.assertEqual(p.returncode, 75, (p.stdout, p.stderr))
        self.assertEqual(p.stdout, b'')

    def test_incremental_edits_preserve_prefix_and_recheck_dependents(self):
        # Log actual elaboration events instead of inferring reuse from timing.
        source = """import Std
#eval IO.FS.withFile "events" .append fun f => f.putStrLn "prefix"
def separator : Nat := 0
def seed : Nat := 1
#eval IO.FS.withFile "events" .append fun f => f.putStrLn (toString seed)
def downstream := seed + separator
example : downstream = 1 := by rfl
"""
        edit = source.replace('by rfl', 'by exact rfl')
        with self.owner():
            for text, status, events in [
                (source, 'clean', ['prefix', '1']),
                (edit, 'clean', ['prefix', '1']),
                (edit.replace('seed : Nat := 1', 'seed : Nat := 2'), 'errors', ['prefix', '1', '2']),
            ]:
                self.file.write_text(text)
                self.assertEqual(self.inspect()['status'], status)
                self.assertEqual((self.root/'events').read_text().splitlines(), events)

    def test_native_type_and_preview_can_share_an_owner(self):
        with self.owner():
            self.file.write_text('example : True := trivial\n')
            self.assertEqual(self.inspect()['status'], 'clean')
            out = sp.check_output([BIN, 'type', 'Std', 'Prod'], cwd=self.root, env=self.env, timeout=120)
            result = json.loads(out)
            self.assertEqual(result['scope'], 'interface')
            self.assertIn('  fst : α\n  snd : β\n', result['signature'])
            self.assertEqual(self.inspect()['status'], 'clean')

    def test_transitive_source_requires_rebuild_and_restart(self):
        self.build(7)
        with self.owner():
            self.file.write_text('import B\nexample : outerValue = 8 := by rfl\n')
            first = self.inspect()
            self.assertEqual(first['status'], 'clean')
            (self.lib/'Unrelated.lean').write_text('def sibling := 3\n')
            self.assertEqual(self.inspect('identity')['environment_id'], first['environment_id'])
            (self.lib/'A.lean').write_text('def innerValue : Nat := 9\n')
            self.stale()
            self.stale()
        self.build(9)
        with self.owner():
            changed = self.inspect()
            self.assertNotEqual(changed['environment_id'], first['environment_id'])
            self.assertEqual(changed['status'], 'errors')
            self.file.write_text('import B\nexample : outerValue = 10 := by rfl\n')
            self.assertEqual(self.inspect()['status'], 'clean')

    def test_artifact_replaced_by_identical_bytes(self):
        self.build(7)
        with self.owner():
            self.file.write_text('import B\nexample : outerValue = 8 := by rfl\n')
            self.assertEqual(self.inspect()['status'], 'clean')
            artifact = self.lib/'A.olean'
            replacement = self.lib/'new'
            replacement.write_bytes(artifact.read_bytes())
            replacement.replace(artifact)
            self.stale()

    def test_concurrent_clients_and_configuration_drift(self):
        with self.owner():
            line = 'example (h : True) : True := by exact h'
            self.file.write_text(line+'\n')
            jobs = [('goal', f':1:{line.index("exact")+2}'), ('hover', f':1:{len(line)}'),
                    ('identity', ''), ('errors', '')]
            with ThreadPoolExecutor(len(jobs)) as pool:
                replies = list(pool.map(lambda args: self.inspect(*args), jobs))
            self.assertEqual(len({r['environment_id'] for r in replies}), 1)
            self.assertTrue(all(r['version'] == 1 and r['status'] == 'clean' for r in replies))
            self.assertEqual(replies[0]['before'][0]['target'], 'True')
            self.assertIn('h : True', replies[1]['contents']['value'])
            self.assertIsNone(replies[3]['first'])
            with (self.root/'lakefile.toml').open('a') as config:
                config.write('# change\n')
            self.stale()

    def test_shadowed_import_cannot_receive_a_strict_record(self):
        self.build(7)
        with self.owner():
            self.file.write_text('import B\nexample : outerValue = 8 := by rfl\n')
            local = self.root/'.lake/build/lib/lean'
            local.mkdir(parents=True)
            (local/'B.olean').write_bytes((self.lib/'B.olean').read_bytes())
            p = sp.run([BIN, 'verify', self.file.name], cwd=self.root, env=self.env,
                       capture_output=True, timeout=60)
            self.assertNotEqual(p.returncode, 0)
            self.assertIn(b'inconsistent package B', p.stderr)
            self.assertEqual(p.stdout, b'')

    def test_header_visibility_and_line_endings(self):
        with self.owner():
            head = b'module\r\n'+b'-- note\r\n'*32
            body = b'import Std\r\nexample : True := trivial\r\n'
            self.file.write_bytes(head + body)
            first = self.inspect()
            self.file.write_bytes(head + b'public ' + body)
            changed = self.inspect()
            self.assertNotEqual(first['environment_id'], changed['environment_id'])
            self.assertEqual(changed['status'], 'clean')

    def test_diagnostics_are_between_revisions_not_clients(self):
        with self.owner():
            self.file.write_text('theorem one : True := by exact 1\ntheorem two : True := by exact 2\n')
            first = self.inspect('errors')
            self.assertEqual((first['declaration'], first['additional']), ('one', 1))
            self.assertEqual(first['delta'], dict(added=2, removed=0, retained=0))
            self.assertEqual(first, self.inspect('errors'))
            self.file.write_text('theorem one : True := by trivial\ntheorem two : True := by exact 2\n')
            preview = self.inspect()
            self.assertEqual(preview['delta']['retained'], [0])
            self.assertEqual(preview['delta']['removed'], [first['first']])
            again = self.inspect('errors')
            self.assertEqual(again['declaration'], 'two')
            self.assertEqual(again['delta'], dict(added=0, removed=1, retained=1))

    def test_open_goals_and_new_import(self):
        with self.owner():
            proof = ('example (a b : Prop) (ha : a) (hb : b) : a ∧ b := by\n'
                     '  constructor\n  · exact ha\n  · exact hb\n')
            self.file.write_text(proof)
            state = self.inspect('goal', ':2:4')
            self.assertEqual([g['target'] for g in state['after']], ['a', 'b'])
            self.file.write_text('import Std\n'+proof)
            new = self.inspect('goal', ':3:4')
            self.assertNotEqual(new['environment_id'], state['environment_id'])
            self.assertEqual(new['after'], state['after'])

    def test_search_path_mismatch(self):
        with self.owner():
            self.file.write_text('example : True := trivial\n')
            self.assertEqual(self.inspect()['status'], 'clean')
            self.stale(LEAN_PATH=str(self.root))

    def test_verify_belongs_to_one_revision(self):
        with self.owner():
            self.file.write_text('example : True := trivial\n')
            verified = self.inspect('verify')
            self.assertEqual((verified['status'], verified['strict_exit']), ('clean', 0))
            self.assertEqual(self.inspect('identity')['strict_exit'], 0)
            self.file.write_text('example : True := by sorry\n')
            changed = self.inspect('identity')
            self.assertNotEqual(verified['source_id'], changed['source_id'])
            self.assertIsNone(changed['strict_exit'])
            result = sp.run([BIN, 'verify', self.file.name], cwd=self.root, env=self.env,
                            capture_output=True, timeout=60)
            self.assertEqual(result.returncode, 1)
            warning = json.loads(result.stdout)
            self.assertEqual((warning['status'], warning['strict_exit']), ('warnings', 1))
            self.assertEqual(self.inspect('identity')['strict_exit'], 1)

    def test_official_file_flags_and_unrecognized_stdin(self):
        def compare(args, code, data=None, **changes):
            env = dict(self.env, **changes)
            ref, got = [sp.run([exe, *args], cwd=self.root, env=env, input=data,
                               capture_output=True, timeout=60) for exe in (TOOLS/'lean', BIN)]
            self.assertEqual(ref.returncode, code, ref.stderr)
            self.assertEqual((got.returncode, got.stdout, got.stderr), (code, ref.stdout, ref.stderr))
            return got.stdout

        with self.owner():
            self.file.write_text('example : True := by exact 3\n')
            for flags in ([], STRICT, ['--json']):
                compare([*flags, self.file.name], 1)
            script = b'#eval IO.getEnv "LG_NAME"\n'
            for name in ('first', 'second'):
                out = compare(['--stdin'], 0, script, LG_MODULE='Demo.Unknown', LG_NAME=name)
                self.assertIn(name.encode(), out)
            compare(['--stdin'], 1, self.file.read_bytes(), LG_MODULE='Demo.Unknown')


if __name__ == '__main__':
    unittest.main()
