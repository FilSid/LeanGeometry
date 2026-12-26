"""Run the large, offline Git diff tests with python3 -B scripts/stress_pr_diff.py.

The histories and diffs are real. PR metadata, reviews and Lean output use
the same synthetic fixtures as the small tests. No Lean or network access.
"""

import argparse
import resource
import subprocess
import sys
import unittest

if __package__:
    from . import ci_scope, pr_certificate, test_pr_diff
    from .test_pr_diff import HEAD, MAIN, REVIEW, TARGET, git, main_report, make_report
else:
    import ci_scope
    import pr_certificate
    import test_pr_diff
    from test_pr_diff import HEAD, MAIN, REVIEW, TARGET, git, main_report, make_report


SIZES = (50_000, 100_000)


class StressDiff(test_pr_diff.GitDiffTests):
    def runTest(self):
        count = self.count
        paper = ci_scope.KAWA
        common = ["README.md"] + [
            prefix + name for prefix in ("", paper + "/", ci_scope.BRIDGE + "/")
            for name in ("lakefile.toml", "lean-toolchain", "lake-manifest.json")]
        base = self.commit(common, self.base)
        git("update-ref", "refs/heads/main", base)

        # These paths select only the root and need no evidence. Both inputs
        # requiring reports sort last, and only the last one selects the paper.
        paths = [f".agents/filler/{i:06}.txt" for i in range(count - 2)]
        paths.extend([MAIN, paper + "/checks/tail.txt"])
        head = self.commit(common + paths, base)
        merge = git("commit-tree", git("write-tree"), "-p", base, "-p", head, "-m", "test merge")
        print(f"{count} changed paths, base {base}, head {head}, merge {merge}", flush=True)

        diff = ci_scope.proposed_changes(base, head, merge=merge)
        self.assertEqual(len(diff.files), count)
        for path, item in zip(paths, diff.files.items(), strict=True):
            self.assertEqual(item, (path, "A"))
        self.assertEqual(pr_certificate.required_scopes(diff.files), {"main", paper})
        expected = {ci_scope.ROOT, paper}
        self.assertEqual(diff.projects, expected)
        print(f"Verified all records, ending at {count - 1} {paths[-2]} and {count} {paths[-1]}")
        del diff, paths

        # Plan at the merge, collect on the trusted base, preflight at the head.
        git("update-ref", "refs/pull/7/merge", merge)
        git("symbolic-ref", "HEAD", "refs/pull/7/merge")
        checked = ci_scope.scope("pull_request", base, merge, head)
        self.assertEqual(checked, expected)
        git("symbolic-ref", "HEAD", "refs/heads/main")
        git("update-ref", "refs/heads/topic", head)
        checkout = str(self.root / head)
        git("clone", "-q", "--sparse", "-b", "topic", str(self.repo), checkout)
        git("-C", checkout, "sparse-checkout", "set", "LeanGeometry", "papers")

        main = main_report().replace(HEAD, head)
        package = make_report(dict(REVIEW, revision=head), paper)
        reports = [main, package]
        claims = [TARGET]
        records, targets, reviews = self.collect(head, merge, checked=checked, reports=reports, claims=claims)
        self.assertEqual(list(records.values()), reports)
        self.assertEqual(targets, claims)
        self.assertEqual(len(reviews), 2)
        self.assertIn(f"{count} path(s)", self.preflight(head, reports=reports, claims=claims))
        print(f"PR and local checks passed with projects {sorted(checked)}, "
              f"reports main and {paper}, claim {TARGET}")

        for missing in sorted(checked):
            with self.subTest(project=missing), self.assertRaisesRegex(ValueError, "additional Lean"):
                self.collect(head, merge, checked=checked - {missing}, reports=reports, claims=claims)
        for error, submitted, names in (
            ("Missing current evidence for main", [package], claims),
            ("Missing current evidence for " + paper, [main], claims),
            ("Claim:", reports, []),
            ("No current certificate", reports, [TARGET + "Other"]),
        ):
            with self.subTest(error=error, checker="PR"), self.assertRaisesRegex(ValueError, error):
                self.collect(head, merge, checked=checked, reports=submitted, claims=names)
            with self.subTest(error=error, checker="local"):
                self.preflight(head, reports=submitted, claims=names, error=error)
        print("Negative cases exercised both missing projects, both missing reports, missing and wrong claims")
        disk = subprocess.check_output(["du", "-sk", self.root], text=True).split()[0]
        print(f"Temporary repositories before cleanup (KiB) {disk}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paths", type=int, choices=SIZES, help="run one size only (default both)")
    count = parser.parse_args().paths
    if count is None:
        # Separate processes give each size its own RSS high-water marks.
        return sum(subprocess.call([sys.executable, "-B", __file__, "--paths", str(n)]) != 0
                   for n in SIZES)
    case = StressDiff()
    case.count = count
    result = unittest.TextTestRunner(stream=sys.stdout).run(case)
    scale = 1024 if sys.platform == "darwin" else 1
    print("Peak RSS (KiB) for test process", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // scale,
          "and largest child", resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // scale)
    return int(not result.wasSuccessful())


if __name__ == "__main__":
    sys.exit(main())
