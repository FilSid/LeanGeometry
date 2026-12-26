"""Exercise the shared PR diff against real temporary Git histories."""

from contextlib import chdir
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import ci_scope, pr_certificate
    from .test_package_evidence import make_report
    from .test_pr_certificate import REPO, REVIEW
else:
    import ci_scope
    import pr_certificate
    from test_package_evidence import make_report
    from test_pr_certificate import REPO, REVIEW

def git(*args, data=b""):
    return subprocess.check_output(["git", *args], input=data).decode("ascii").strip()


class GitDiffTests(unittest.TestCase):
    def setUp(self):
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        env.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1",
                   GIT_AUTHOR_NAME="Fixture", GIT_COMMITTER_NAME="Fixture",
                   GIT_AUTHOR_EMAIL="test@example.org", GIT_COMMITTER_EMAIL="test@example.org")
        self.enterContext(patch.dict(os.environ, env, clear=True))
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.repo = self.root / "repo"
        git("init", "-q", "-b", "main", str(self.repo))
        self.enterContext(chdir(self.repo))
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

    def collect(self, head, merge, *, checked=ci_scope.ALL, reports=(), claims=(), fork=REPO):
        base = ci_scope.commit("refs/heads/main")
        pull = f"repos/{REPO}/pulls/7"
        body = [f"Claim: {name}" for name in claims]
        responses = {}
        for cid, text in enumerate(reports, 1):
            body.append(f"Certificate: https://github.com/{REPO}/pull/7#issuecomment-{cid}")
            responses[f"repos/{REPO}/issues/comments/{cid}"] = dict(
                id=cid, body=text, issue_url=f"https://api.github.com/repos/{REPO}/issues/7")
        responses[pull] = dict(number=7, state="open", body="\n".join(body), merge_commit_sha=merge,
                               head=dict(sha=head, repo=dict(full_name=fork)),
                               base=dict(sha=base, ref="main", repo=dict(full_name=REPO)))
        # Only PR metadata and certificate comments are available through the API.
        return pr_certificate.collect(REPO, 7, head, base, merge=merge, checked=checked,
                                      fetch=responses.__getitem__)

    def test_docs_and_special_modes(self):
        head = self.commit(["docs/Guide.md"], self.base)
        merge = self.commit(["docs/Guide.md"], self.base, head)
        self.assertEqual(self.collect(head, merge, checked=set()), ({}, [], []))
        git("checkout", "-q", "--detach", merge)
        with self.assertRaisesRegex(ValueError, "checker checkout"):
            self.collect(head, merge)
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
        git("update-ref", "refs/heads/main", base)
        with self.assertRaisesRegex(ValueError, "additional Lean"):
            self.collect(head, merge, checked={ci_scope.BRIDGE})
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

    def test_fork_merge_ref_keeps_checker_on_base(self):
        # The upstream has no branch for this head. As on GitHub, only the
        # synthetic merge ref needs to be fetched by the trusted job.
        fork = self.root / "fork"
        git("clone", "-q", "--no-local", str(self.repo), str(fork))
        with chdir(fork):
            head = self.commit(["scripts/pr_certificate.py"], self.base)
        git("fetch", "-q", str(fork), head)
        merge = self.commit(["scripts/pr_certificate.py"], self.base, head)
        git("update-ref", "refs/pull/7/merge", merge)
        checker = self.root / "checker"
        git("clone", "-q", "--no-local", str(self.repo), str(checker))
        with chdir(checker):
            self.assertNotEqual(subprocess.run(["git", "cat-file", "-e", head]).returncode, 0)
            git("fetch", "-q", "--no-tags", "--no-recurse-submodules", "origin", "refs/pull/7/merge")
            self.assertEqual(ci_scope.commit("FETCH_HEAD"), merge)
            self.assertEqual(self.collect(head, merge, checked={"."}, fork="other/fork"), ({}, [], []))
            self.assertEqual(ci_scope.commit("HEAD"), self.base)
            self.assertFalse(Path("scripts/pr_certificate.py").exists())

    def test_new_and_removed_paper_config(self):
        paper = "papers/New"
        paths = ["README.md", paper + "/lakefile.toml"]
        head = self.commit(paths, self.base)
        merge = self.commit(paths, self.base, head)
        report = make_report(dict(REVIEW, revision=head), paper)
        with self.assertRaisesRegex(ValueError, "registration"):
            self.collect(head, merge, reports=[report])
        checked = ci_scope.ALL | {paper}
        with self.assertRaisesRegex(ValueError, "Missing current evidence"):
            self.collect(head, merge, checked=checked)
        self.collect(head, merge, reports=[report], checked=checked)
        git("update-ref", "refs/heads/main", head)
        removed = self.commit(["README.md"], head)
        tested = self.commit(["README.md"], head, removed)
        with self.assertRaisesRegex(ValueError, "Missing current evidence"):
            self.collect(removed, tested)
        with self.assertRaisesRegex(ValueError, "registration"):
            self.collect(removed, tested, checked=checked)
        self.collect(removed, tested, reports=[make_report(dict(REVIEW, revision=removed), paper)])
