"""Exercise the shared PR diff against real temporary Git histories."""

from contextlib import chdir
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import ci_scope
else:
    import ci_scope


def git(*args, data=b""):
    return subprocess.check_output(["git", *args], input=data).decode("ascii").strip()


class GitDiffTests(unittest.TestCase):
    def setUp(self):
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        env.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1")
        self.enterContext(patch.dict(os.environ, env, clear=True))
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.repo = self.root / "repo"
        git("init", "-q", "-b", "main", str(self.repo))
        self.enterContext(chdir(self.repo))
        git("config", "user.name", "Fixture")
        git("config", "user.email", "test@example.org")
        self.blob = git("hash-object", "-w", "--stdin", data=b"fixture\n")
        self.base = self.commit(["README.md"])
        git("update-ref", "refs/heads/main", self.base)

    def commit(self, paths, *parents, mode="100644", blob=None):
        # Build real trees in one pass, without creating thousands of worktree files.
        git("read-tree", "--empty")
        prefix = f"{mode} {blob or self.blob}\t".encode()
        git("update-index", "-z", "--index-info",
            data=b"".join(prefix + os.fsencode(path) + b"\0" for path in paths))
        args = [a for parent in parents for a in ("-p", parent)]
        return git("commit-tree", git("write-tree"), *args, "-m", "fixture")

    def test_docs_and_special_modes(self):
        head = self.commit(["docs/Guide.md"], self.base)
        merge = self.commit(["docs/Guide.md"], self.base, head)
        git("checkout", "-q", "--detach", merge)
        self.assertEqual(ci_scope.scope("push", self.base, merge, None), set())
        self.assertEqual(ci_scope.scope("pull_request", self.base, merge, head), set())
        for mode in ("120000", "100755"):
            tip = self.commit(["README.md"], self.base, mode=mode)
            self.assertEqual(ci_scope.proposed_changes(self.base, tip).projects, ci_scope.ALL)
        with self.assertRaisesRegex(ValueError, "No changes"):
            ci_scope.proposed_changes(self.base, self.base)

    def test_base_advance_and_union_with_actual_merge(self):
        base = self.commit(["README.md", "LeanGeometry/BaseOnly.lean"], self.base)
        path = ci_scope.BRIDGE + "/Lib.lean"
        head = self.commit(["README.md", path], self.base)
        merge = self.commit(["README.md", "LeanGeometry/BaseOnly.lean", "LeanGeometry.lean",
                             ci_scope.KAWA + "/checks/test.txt"], base, head)
        proposed = ci_scope.proposed_changes(base, head)
        self.assertEqual(proposed.files, {path: "A"})
        self.assertEqual(proposed.projects, {ci_scope.BRIDGE})
        self.assertEqual(ci_scope.proposed_changes(base, head, merge=merge).projects, ci_scope.ALL)
        git("checkout", "-q", "--detach", merge)
        self.assertEqual(ci_scope.scope("pull_request", base, merge, head), ci_scope.ALL)

    def test_paths_are_lossless_and_repository_relative(self):
        names = ["-dash", "a\nline", "b\r\nline", "tab\tname", " space ", "C:drive",
                 "quote\"\\.lean", "集/合", os.fsdecode(b"raw-\xff.lean")]
        tip = self.commit(names, self.base)
        git("config", "diff.relative", "true")
        Path("subdir").mkdir()
        with chdir("subdir"):
            diff = ci_scope.proposed_changes(self.base, tip)
        self.assertEqual(diff.files, {"README.md": "D", **dict.fromkeys(names, "A")})
        self.assertEqual(diff.projects, ci_scope.ALL)

    def test_invalid_commits_and_parents(self):
        tip = self.commit(["docs/Guide.md"], self.base)
        merge = self.commit(["docs/Guide.md"], self.base, tip)
        for base, head, sha in [(tip, self.base, merge), (self.base, tip, tip),
                                (self.base, tip, "f" * 40), (self.base, tip[:10], merge),
                                (self.blob, tip, merge), (self.base, "--all", merge)]:
            with self.subTest(base=base, head=head, sha=sha), self.assertRaises(ValueError):
                ci_scope.proposed_changes(base, head, merge=sha)
        with self.assertRaisesRegex(ValueError, "checkout"):
            ci_scope.scope("pull_request", self.base, merge, tip)

    def test_ambiguous_or_missing_merge_base(self):
        x = self.commit(["x"], self.base)
        y = self.commit(["y"], self.base)
        left = self.commit(["x", "y"], x, y)
        right = self.commit(["x", "y", "z"], y, x)
        with self.assertRaisesRegex(ValueError, "exactly one merge base"):
            ci_scope.proposed_changes(left, right)
        with self.assertRaisesRegex(ValueError, "merge-base"):
            ci_scope.proposed_changes(left, self.commit(["unrelated"]))

    def test_shallow_history_and_missing_blob(self):
        tip = self.commit(["docs/Guide.md"], self.base)
        git("update-ref", "refs/heads/main", tip)
        git("clone", "--quiet", "--depth=2", self.repo.as_uri(), str(self.root / "shallow"))
        with chdir(self.root / "shallow"), self.assertRaisesRegex(ValueError, "shallow"):
            ci_scope.proposed_changes(self.base, tip)
        # Both commits still exist. Even a metadata-only rename needs complete inputs.
        (Path(".git/objects") / self.blob[:2] / self.blob[2:]).rename(self.root / "missing")
        with self.assertRaisesRegex(ValueError, "Git rev-list"):
            ci_scope.proposed_changes(self.base, tip)
