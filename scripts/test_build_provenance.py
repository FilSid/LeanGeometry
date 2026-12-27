"""Exercise the producer and issuer with real Git, disposable files and recording tools."""

from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import acceptance, build_provenance as producer
else:
    import acceptance
    import build_provenance as producer


class ProvenanceTests(unittest.TestCase):
    def setUp(self):
        workspace = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.root = workspace / "project"
        self.record = workspace / "cold"
        self.review = workspace / "review"
        self.artifact = self.root / ".lake/build/lib/lean/LeanGeometry.olean"
        self.root.mkdir()
        for folder in ("docs", "scripts", "LeanGeometry"):
            (self.root / folder).mkdir()
        (self.root / ".gitignore").write_text(".lake/\n")
        (self.root / "lean-toolchain").write_text("pinned")
        (self.root / "lake-manifest.json").write_text('{"packages":[]}')
        (self.root / "docs/upstreams.json").write_text(json.dumps({"project": {"lean_revision": "a"*40}}))
        (self.root / "LeanGeometry/Probe.lean").touch()
        for name in ("check_imports", "check_dependency_lock", "check_samples", "check_independent"):
            (self.root / f"scripts/{name}.py").touch()
        (self.root / "scripts/check_external.py").write_text(
            "print('Checked 5 source maps and 189 maintained module records.')")
        for program, text in {
            "lean": 'echo "$HASH"',
            "lake": r'''
test "$LAKE_NO_CACHE/$LAKE_ARTIFACT_CACHE/$MATHLIB_NO_CACHE_ON_UPDATE" = 1/false/1
test -n "$LAKE_CACHE_DIR" && test -n "$MATHLIB_CACHE_DIR"
test -z "${MATHLIB_CACHE_GET_URL-}${MATHLIB_CACHE_BASE_URL-}${MATHLIB_CACHE_FROM-}${MATHLIB_CACHE_REPO_SCOPE-}"
case "$*" in
    'env lean --githash'|'env lean --version') echo "${LAKE_HASH:-$HASH}" ;;
    'build --wfail')
        mkdir -p .lake/build/lib/lean
        echo lean > .lake/build/lib/lean/LeanGeometry.olean
        echo "Build completed successfully (5 jobs)." ;;
    'test --wfail') echo 'Verified tests' ;;
    *--stdin)
        if test "${ALTER-}" = product; then echo broken > .lake/build/lib/lean/LeanGeometry.olean; fi
        if test "${ALTER-}" = cache; then mkdir -p "$LAKE_CACHE_DIR"; touch "$LAKE_CACHE_DIR/history"; fi
        echo 'Provider LeanGeometry.probe LeanGeometry.Probe'
        echo 'theorem LeanGeometry.probe : True'
        echo "'LeanGeometry.probe' does not depend on any axioms" ;;
    *LibraryAxioms.lean) echo 'Checked 5 declarations (2 private) in 1 modules. Axioms []' ;;
    *) test "$1" = env ;;
esac
''',
        }.items():
            path = workspace / program
            path.write_text("#!/bin/sh\nset -eu\n" + text + "\n")
            path.chmod(0o755)
        self.enterContext(patch.dict(os.environ, PATH=str(workspace) + os.pathsep + os.environ["PATH"],
                                     HASH="a"*40, MATHLIB_CACHE_GET_URL="override",
                                     MATHLIB_CACHE_BASE_URL="override", MATHLIB_CACHE_FROM="override",
                                     MATHLIB_CACHE_REPO_SCOPE="override"))
        self.enterContext(patch.object(acceptance, "ROOT", self.root))
        for args in (("init", "-q"), ("add", "."), ("-c", "user.name=Writer", "-c", "user.email=w@example.org",
                                                  "commit", "-qm", "Prepare fixture")):
            subprocess.run(("git", *args), cwd=self.root, check=True)
        self.revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True, cwd=self.root).strip()
        self.review.write_text(json.dumps(dict(revision=self.revision, author="Writer", reviewer="Reader",
                                              verdict="pass", source="Fixture", claim="Probe",
                                              comparison="Fixture only", module="LeanGeometry.Probe",
                                              declarations=["LeanGeometry.probe"])))
        self.enterContext(redirect_stdout(StringIO()))
        producer.record(self.root, self.record, None)

    def approve(self):
        (self.record / "approved.sha256").write_text(producer.sha(self.record / "record.json") + "\n")

    def issue(self, *, ok=False):
        with redirect_stderr(StringIO()) as log, redirect_stdout(StringIO()) as out:
            status = acceptance.main(["--provenance", self.record, self.review])
        self.assertEqual(status, 0 if ok else 1, out.getvalue())
        if ok:
            acceptance.parse_certificate(out.getvalue(), self.revision)
            self.assertIn(producer.sha(self.record / "record.json"), log.getvalue())
        else:
            self.assertIn("**NOT READY**", out.getvalue())
        return out.getvalue()

    def test_requires_actual_approved_production(self):
        self.assertIn("approved.sha256", self.issue())
        (self.record / "approved.sha256").write_text(f"Build provenance: PASS {self.revision}\nText")
        self.assertIn("approval", self.issue())
        self.approve()
        self.issue(ok=True)
        with patch.dict(os.environ, HASH="b"*40):
            self.assertIn("compiler", self.issue())
        with patch.dict(os.environ, ALTER="cache"):
            self.assertIn("cache contents", self.issue())
        with patch.dict(os.environ, ALTER="product"):
            self.assertIn("products changed", self.issue())

    def test_reject_changed_resealed_or_missing_log(self):
        self.approve()
        path = self.record / "0.log"
        original = path.read_bytes()
        path.write_bytes(original.replace(b"5 jobs", b"6 jobs"))
        self.assertIn("differ", self.issue())
        for replacement in (b"pending", b"Exit 1", b"error: failed", b"downloaded artifact", b"restored artifact from cache"):
            path.write_bytes(original.replace(b"Build completed", replacement + b"\nBuild completed"))
            if replacement == b"pending":
                path.write_bytes(path.read_bytes().replace(b"Exit 0", b"Exit 1"))
            record = self.record / "record.json"
            data = json.loads(record.read_bytes())
            data["steps"][0]["sha256"] = producer.sha(path)
            record.write_text(json.dumps(data))
            self.approve()
            self.issue()
        path.unlink()
        self.assertIn("0.log", self.issue())

    def test_silent_incremental_test_must_complete(self):
        path = self.record / "1.log"
        path.write_bytes(path.read_bytes().replace(b"Verified tests\n", b""))
        record = self.record / "record.json"
        data = json.loads(record.read_bytes())
        data["steps"][1]["sha256"] = producer.sha(path)
        record.write_text(json.dumps(data))
        self.approve()
        self.issue(ok=True)
        path.write_bytes(path.read_bytes()[:-8])
        self.assertIn("exit", self.issue())

    def test_activity_not_declaration_names(self):
        producer.check_diagnostics("def download : Nat\ninfo: Trial.lean:1:1: cache hit\n#check Cache.download")
        for event in ("✔ [5/9] Fetched Mathlib.Data.Test (1.3s)",
                      "✔ [5/9] Unpacked Mathlib.Data.Test (1.3s)",
                      "info: pkg: downloading build outputs for revision ab1234",
                      "info: pkg: downloading artifact 42", "Already decompressed 2 file(s)",
                      "Attempting to download 8 file(s)", "trace: restored artifact from cache to: abc"):
            with self.subTest(event=event), self.assertRaisesRegex(ValueError, "cache activity"):
                producer.check_diagnostics(event)

    def test_reject_wrong_inputs_and_conflicts(self):
        path = self.record / "record.json"
        original = path.read_text()
        for key in ("revision", "tree", "manifest", "compiler", "toolchain", "distribution"):
            path.write_text(json.dumps({**json.loads(original), key: "wrong"}))
            self.approve()
            self.assertIn("wrong producer", self.issue())
        path.write_text('{"revision":"wrong",' + original[1:])
        self.approve()
        self.assertIn("duplicate", self.issue())

    def test_mismatched_lake_compiler(self):
        self.approve()
        with patch.dict(os.environ, LAKE_HASH="b"*40):
            with self.assertRaisesRegex(ValueError, "Lake compiler"):
                producer.record(self.root, self.record.parent / "wrong", self.record)
            self.assertIn("Lake compiler", self.issue())
        self.issue(ok=True)

    def test_incremental_verification_and_cold_start(self):
        self.approve()
        with self.assertRaisesRegex(ValueError, "Unverified product"):
            producer.record(self.root, self.record.parent / "dirty", None)
        prior = self.record
        self.record = prior.parent / "next"
        producer.record(self.root, self.record, prior)
        self.approve()
        self.issue(ok=True)
        (prior / "1.log").unlink()
        self.assertIn("1.log", self.issue())
        with self.assertRaises(OSError):
            producer.record(self.root, prior.parent / "broken", self.record)
