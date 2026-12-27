"""Offline tests of PR certificate collection. No GitHub or Lean processes."""

import hashlib
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import acceptance, ci_scope, pr_certificate
    from .test_package_evidence import make_report
else:
    import acceptance
    import ci_scope
    import pr_certificate
    from test_package_evidence import make_report


REPO = "owner/geometry"
HEAD, BASE = "a" * 40, "b" * 40
PULL = f"repos/{REPO}/pulls/7"
MERGE = "c" * 40
MAIN = "LeanGeometry/GMT/Rectifiable/Density.lean"
BRIDGE = "papers/Tosatti-KAWA/QinBridge"
OTHER = f"{BRIDGE}/KawaQin.lean"
REVIEW = dict(revision=HEAD, claim="Fixture claim", source="Test specification",
              author="Writer", reviewer="Reader", comparison="Fixture comparison", verdict="pass")
TARGET = "LeanGeometry.GMT.HasUnitTangentAt.hasDensityAt"
OTHER_TARGET = "LeanGeometry.GMT.Varifold.weight_apply"


def separate(**changes):
    return make_report(REVIEW, changes.pop("package", BRIDGE), **changes)


def main_report():
    review = dict(REVIEW, module="LeanGeometry.GMT.Rectifiable.Density",
                  declarations=[TARGET])
    name = review["declarations"][0]
    return acceptance._report(
        review, "Checked 5 declarations (2 private) in 1 modules. Axioms [propext]",
        f"Provider {name} {review['module']}\ntheorem {name} : True\n'{name}' depends on axioms: [propext]",
    ).strip()


class CollectorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = main_report()

    def setUp(self):
        self.pr = dict(number=7, head=dict(sha=HEAD), state="open", merge_commit_sha=MERGE,
                       body=f"Claim: {TARGET}\n",
                       base=dict(sha=BASE, ref="main", repo=dict(full_name=REPO)))
        # Mixed root dependency and library changes retain the full migration checks.
        self.files = {MAIN: "M", "lake-manifest.json": "M"}
        self.responses = {}

    def attach(self, cid, report):
        self.pr["body"] += f"Certificate: https://github.com/{REPO}/pull/7#issuecomment-{cid}\n"
        comment = dict(id=cid, body=report, issue_url=f"https://api.github.com/repos/{REPO}/issues/7")
        self.responses[f"repos/{REPO}/issues/comments/{cid}"] = comment
        return comment

    def collect(self, *, checked=pr_certificate.ci_scope.ALL, **updates):
        snapshots = iter((self.pr, {**self.pr, **updates}))

        def fetch(path):
            return next(snapshots) if path == PULL else self.responses[path]

        diff = ci_scope.Diff(self.files, set().union(*(ci_scope.projects(p) for p in self.files)))
        with patch.object(ci_scope, "commit", return_value=BASE), \
                patch.object(ci_scope, "proposed_changes", return_value=diff):
            return pr_certificate.collect(REPO, 7, HEAD, BASE, merge=MERGE, fetch=fetch, checked=checked)[0]

    def test_mixed_import_evidence_is_bound_to_role_and_entry(self):
        module = "LeanGeometry.Imports.Bundles"
        local = "CovariantDerivative.trivial_contMDiff"
        reused = "CovariantDerivative.trivial_apply"
        provider = "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial"
        expected = {local: module, reused: provider}
        review = dict(REVIEW, module=module, declarations=list(expected), providers=expected)
        client = "\n".join(f"Provider {name} {owner}" for name, owner in expected.items())
        for name in expected:
            client += f"\ntheorem {name} : True\n'{name}' depends on axioms: [propext]"
        report = acceptance._report(review, "Checked 1 declarations (0 private) in 1 modules. Axioms [propext]",
                                    client).strip()
        self.pr["body"] = f"Claim: {local}\nClaim: {module}::{reused}\n"
        comment = self.attach(14, report)
        self.assertEqual(self.collect(), {"14": report})
        self.assertEqual(acceptance.parse_certificate(report, HEAD)["providers"], expected)
        comment["body"] = report.replace("Axioms [propext]", "Axioms []")
        with self.assertRaisesRegex(ValueError, "axiom"):
            self.collect()
        comment["body"] = report
        body = self.pr["body"]
        for wrong in (reused, f"LeanGeometry::{reused}", f"{module}::{local}"):
            self.pr["body"] = body.replace(f"{module}::{reused}", wrong)
            with self.subTest(wrong=wrong), self.assertRaisesRegex(ValueError, "No current certificate"):
                self.collect()
        self.pr["body"] = body
        for wrong in (report.replace(provider, module, 1), report.replace(f"Provider {local} {module}",
                      f"Provider {local} {provider}"), report.replace(f"-- Expected provider {local} {module}\n", "")):
            comment["body"] = wrong
            with self.assertRaises(ValueError):
                self.collect()

    def test_root_name_reuse_and_namespace_collision(self):
        module = "LeanGeometry.Imports.Riemannian"
        owner = "Mathlib.Geometry.Manifold.Riemannian.Basic"
        for name in ("norm_tangentSpace_vectorSpace", "LeanGeometry.fromExternal"):
            review = dict(REVIEW, module=module, declarations=[name], providers={name: owner})
            audit = "Checked 1 declarations (0 private) in 1 modules. Axioms []"
            output = f"Provider {name} {owner}\ntheorem {name} : True\n'{name}' depends on axioms: [propext]"
            report = acceptance._report(review, audit, output)
            for expected in (name, "LeanGeometry.Other::" + name):
                with self.assertRaisesRegex(ValueError, "No current certificate"):
                    pr_certificate.check_coverage({"main"}, [expected], [report], HEAD)
            pr_certificate.check_coverage({"main"}, [module + "::" + name], [report], HEAD)
            # A pure re-export consumes no local declaration, even inside our namespace.
            pr_certificate.check_coverage({"main"}, [module + "::" + name],
                                          [report.replace("0 private", "1 private")], HEAD)
            with self.assertRaisesRegex(ValueError, "Conflicting providers"):
                pr_certificate.check_coverage({"main"}, [module + "::" + name, name],
                                              [report, report.replace(owner, module).replace(
                                                  "Axioms []", "Axioms [propext]")], HEAD)
            with self.assertRaisesRegex(ValueError, "provider"):
                acceptance._report(dict(review, providers={}), audit, output)

    def test_consistent_declarations_across_reports(self):
        report = self.report.replace("Axioms [propext]", "Axioms [propext, Quot.sound]")
        self.attach(10, report)
        other = self.attach(11, report)
        self.assertEqual(len(self.collect()), 2)
        for old, new, error in [
            ("2 private", "6 private", "private"),
            ("Axioms [propext, Quot.sound]", "Axioms [Quot.sound]", "axiom"),
            (f"theorem {TARGET} : True", f"theorem {TARGET} : False", "signature"),
            (f"theorem {TARGET} : True", f"theorem {TARGET} :\n  True", "Replay both clients"),
            ("axioms: [propext]", "axioms: [Quot.sound]", "axiom"),
        ]:
            with self.subTest(new=new), self.assertRaisesRegex(ValueError, error):
                other["body"] = report.replace(old, new)
                self.collect()

    def test_whole_library_summary_agrees_across_imports(self):
        report = self.report.replace("Axioms [propext]", "Axioms [propext, Quot.sound]")
        root = report.replace("public import LeanGeometry.GMT.Rectifiable.Density", "public import LeanGeometry")
        self.attach(10, report)
        second = self.attach(11, root.replace("propext, Quot.sound", "Quot.sound, propext"))
        self.assertEqual(len(self.collect()), 2)
        for old, new in [
            ("5 declarations", "6 declarations"),
            ("2 private", "3 private"),
            ("1 modules", "2 modules"),
            ("propext, Quot.sound", "propext, Classical.choice"),
        ]:
            with self.subTest(new=new), self.assertRaisesRegex(ValueError, "Conflicting library audits"):
                second["body"] = root.replace(old, new)
                self.collect()

    def test_public_inventory_counts_distinct_local_definitions(self):
        with self.assertRaisesRegex(ValueError, "nonprivate"):
            pr_certificate.check_coverage({"main"}, [TARGET], [self.report.replace("2 private", "5 private")], HEAD)
        report = self.report.replace("2 private", "4 private").replace("1 modules", "2 modules")
        root = report.replace("public import LeanGeometry.GMT.Rectifiable.Density", "public import LeanGeometry")
        pr_certificate.check_coverage({"main"}, [TARGET], [report, root], HEAD)
        for other in (root.replace(TARGET, OTHER_TARGET),
                      root.replace("LeanGeometry.GMT.Rectifiable.Density", "LeanGeometry.Other")):
            with self.subTest(other=other), self.assertRaisesRegex(ValueError, "nonprivate"):
                pr_certificate.check_coverage({"main"}, [TARGET], [report, other], HEAD)

    def test_axiom_order_and_import_context(self):
        report = self.report.replace("Axioms [propext]", "Axioms [propext, Quot.sound]")
        complete = report.replace("axioms: [propext]", "axioms: [propext, Quot.sound]")
        self.attach(10, complete)
        self.attach(11, report.replace("axioms: [propext]", "axioms: [Quot.sound,\n propext]"))
        # A separate entry may pretty-print the same type differently.
        root = complete.replace("public import LeanGeometry.GMT.Rectifiable.Density", "public import LeanGeometry")
        self.attach(12, root.replace(" : True", " :\n  True"))
        self.assertEqual(len(self.collect()), 3)

    def test_documentation_scope_rechecks_git_paths(self):
        self.pr["body"] = None
        self.files = {"README.md": "M"}
        self.assertEqual(self.collect(checked=set()), {})
        for path in ["test/Check.lean", "docs/knowledge-map.md", "lake-manifest.json"]:
            self.files = {"README.md": "A", path: "D"}
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "additional Lean"):
                self.collect(checked=set())

    def test_ordinary_library_change_needs_ci_and_no_comment_or_claim_protocol(self):
        self.files = {MAIN: "A", "test/LeanGeometryTests/GMT.lean": "M"}
        for body in (None, "", "Claim: a sentence.\nCertificate: example"):
            self.pr["body"] = body
            with self.subTest(body=body), patch.object(pr_certificate, "body_fields",
                                                       side_effect=AssertionError):
                self.assertEqual(self.collect(checked={"."}), {})
        with self.assertRaisesRegex(ValueError, "additional Lean"):
            self.collect(checked=set())

    def test_package_or_pin_change_keeps_library_reports(self):
        self.pr["body"] = "Ordinary work"
        for path in (*pr_certificate.PACKAGE_INPUTS, "docs/upstreams.json", "external/X/SOURCE_MAP.json",
                     "external/X/F.lean", OTHER):
            self.files = {MAIN: "M", path: "M"}
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "Missing current evidence.*main"):
                self.collect()

    def test_ordinary_receipt_binds_checks_without_asserting_review(self):
        with tempfile.TemporaryDirectory() as temp:
            summary = Path(temp) / "summary"
            env = dict(GITHUB_REPOSITORY=REPO, PR_NUMBER="7", PR_HEAD=HEAD, PR_BASE=BASE,
                       GITHUB_SHA=MERGE, RUNNER_TEMP=temp, GITHUB_STEP_SUMMARY=str(summary),
                       CI_SCOPE='["."]', CI_RUNNERS='[{"package":"."}]')
            with patch.dict(os.environ, env), patch.object(pr_certificate, "collect",
                                                           return_value=({}, [], [])):
                self.assertEqual(pr_certificate.main(), 0)
            folder = Path(temp) / "pr-evidence"
            self.assertEqual(list(folder.iterdir()), [folder / "verification.md"])
            receipt = (folder / "verification.md").read_text()
            self.assertEqual(receipt, summary.read_text())
            for value in (REPO, "#7", HEAD, MERGE, BASE, "passed for LeanGeometry",
                          "independent review", "no mathematical verdict"):
                self.assertIn(value, receipt)
            self.assertNotIn("distinct declared", receipt)

    def test_paper_report_cannot_cover_an_omitted_dependency_check(self):
        self.pr["body"] = None
        self.files = {"papers/Tosatti-KAWA/KAWANegative.lean": "M"}
        with self.assertRaisesRegex(ValueError, "additional Lean"):
            self.collect(checked={"papers/Tosatti-KAWA"})

    def test_docs_receipt_never_claims_a_lean_build(self):
        with tempfile.TemporaryDirectory() as temp:
            summary = Path(temp) / "summary"
            env = dict(GITHUB_REPOSITORY=REPO, PR_NUMBER="7", PR_HEAD=HEAD, PR_BASE=BASE,
                       GITHUB_SHA="f"*40, RUNNER_TEMP=temp, GITHUB_STEP_SUMMARY=str(summary),
                       CI_SCOPE="[]", CI_RUNNERS="[]")
            with patch.dict(os.environ, env), patch.object(pr_certificate, "collect",
                                                            return_value=({}, [], [])):
                self.assertEqual(pr_certificate.main(), 0)
            self.assertIn("Lean build and audits were skipped", summary.read_text())

    def test_tooling_only(self):
        self.pr["body"] = None
        self.files = {"scripts/ProofDependencies.lean": "A"}
        self.assertEqual(self.collect(), {})
        self.pr["body"] = (acceptance.ROOT / ".github/PULL_REQUEST_TEMPLATE.md").read_text()
        self.assertEqual(self.collect(), {})

    def test_runner_reads_github_json(self):
        with patch.object(pr_certificate.subprocess, "check_output", return_value='{"state":"open"}') as gh:
            self.assertEqual(pr_certificate.api(PULL), {"state": "open"})
            gh.assert_called_once_with(["gh", "api", PULL], text=True)

    def test_mixed_packages(self):
        self.files = {MAIN: "M", OTHER: "M"}
        self.attach(11, self.report.replace("\n", "\r\n"))
        with self.assertRaisesRegex(ValueError, BRIDGE):
            self.collect()
        self.attach(12, separate())
        self.assertEqual(self.collect(), {"11": self.report, "12": separate()})

    def test_delivered_names_need_matching_reports(self):
        self.attach(11, self.report)
        body = self.pr["body"]
        for target in (OTHER_TARGET, TARGET + "_more", "Other.name", "", TARGET + " extra"):
            self.pr["body"] = body.replace(TARGET, target)
            with self.subTest(target=target), self.assertRaises(ValueError):
                self.collect()
        self.pr["body"] = body.split("\n", 1)[1]
        with self.assertRaisesRegex(ValueError, "Claim:"):
            self.collect()
        self.pr["body"] = body + f"  Claim: {OTHER_TARGET}\n"
        self.attach(12, separate(declarations=[OTHER_TARGET]))
        with self.assertRaisesRegex(ValueError, OTHER_TARGET):
            self.collect()
        self.attach(13, self.report.replace(TARGET, OTHER_TARGET))
        self.assertEqual(len(self.collect()), 3)

    def test_package_configuration_alone(self):
        for package in ("examples/starter", "papers/Tosatti-KAWA", BRIDGE, "compat/qin", "compat/openga"):
            files = [package + "/lake-manifest.json"]
            self.assertEqual(pr_certificate.required_scopes(files), {package})

    def test_starter_alternative_lakefile_also_requires_evidence(self):
        config = "examples/starter/mathlib.toml"
        for paths in ([config], [config, "README.md"]):
            self.assertEqual(pr_certificate.required_scopes(paths), {"examples/starter"})

    def test_new_paper_rollout_needs_full_matrix_and_own_report(self):
        paper = "papers/Fourth.1"
        old = pr_certificate.ci_scope.ALL
        self.pr["body"] = ""
        self.files = {paper + "/lakefile.toml": "A"}
        with self.assertRaisesRegex(ValueError, "Missing current evidence"):
            self.collect(checked=old | {paper})
        self.attach(11, separate(package=paper))
        for incomplete in (old, {paper}, old | {paper, "papers/Other"}):
            with self.subTest(checked=incomplete), self.assertRaises(ValueError):
                self.collect(checked=incomplete)
        self.assertEqual(len(self.collect(checked=old | {paper})), 1)

    def test_runner_matrix_conservation(self):
        pair = {"package": ci_scope.KAWA, "also": BRIDGE}
        solo = {"package": "."}
        targets = sorted(ci_scope.ALL)
        pr_certificate.verify_matrix(targets, [solo, pair])
        for scope, runners in [
            (targets, [pair]), (targets, [solo, solo, pair]), (targets + ["."], [solo, solo, pair]),
            (targets, [solo, {"package": BRIDGE, "also": ci_scope.KAWA}]),
            (targets, [pair, {**solo, "extra": True}]), ([], [solo]), ([], None),
        ]:
            with self.subTest(runners=runners), self.assertRaises(ValueError):
                pr_certificate.verify_matrix(scope, runners)

    def test_paper_stdin_clients_are_lean_inputs(self):
        paper = "papers/Tosatti-KAWA"
        for package in (paper, BRIDGE):
            for folder in ("checks", "review"):
                path = f"{package}/{folder}/client.txt"
                changes = [path]
                self.assertEqual(pr_certificate.required_scopes(changes), {package})
                changes = [path, "README.md"]
                self.assertEqual(pr_certificate.required_scopes(changes), {package})
        logs = [paper + "/docs/KernelReplay.txt"]
        self.assertFalse(pr_certificate.required_scopes(logs))

    def test_nested_paper_sources_follow_the_closest_lakefile(self):
        child = "papers/Tosatti-KAWA/Extra"
        changes = [f"{child}/{f}" for f in
                   ("Lib/Nested.lean", "lean-toolchain", "lakefile.toml")]
        self.assertEqual(pr_certificate.required_scopes(changes), {child})
        changes.append("papers/Tosatti-KAWA/KAWANegative.lean")
        self.assertEqual(pr_certificate.required_scopes(changes), {child, "papers/Tosatti-KAWA"})

    def test_rename_needs_both_packages(self):
        self.files = {MAIN: "D", OTHER: "A"}
        self.attach(12, separate())
        with self.assertRaisesRegex(ValueError, "main"):
            self.collect()

    def test_metadata_drift(self):
        self.attach(11, self.report)
        for self.files in (self.files, {MAIN: "M"}):
            for change in (dict(head=dict(sha=BASE)), dict(base=dict(self.pr["base"], sha=HEAD)),
                           dict(base=dict(self.pr["base"], ref="other")),
                           dict(base=dict(self.pr["base"], repo={"full_name": "other/repo"})),
                           dict(number=8), dict(merge_commit_sha=None), dict(merge_commit_sha=BASE),
                           dict(state="closed"), dict(body="Edited")):
                with self.subTest(files=self.files, change=change), self.assertRaises(ValueError):
                    self.collect(**change)

    def test_duplicate_claim_is_not_extra_coverage(self):
        self.attach(7, self.report)
        self.pr["body"] += f"Claim: {TARGET}  \n"
        with self.assertRaisesRegex(ValueError, "Duplicate claim"):
            self.collect()
        # The same upstream declaration can be advertised through two different imports.
        pr_certificate.validate_claims(["LeanGeometry.A::foo", "LeanGeometry.B::foo"])

    def test_changed_comment_during_collection(self):
        original = self.attach(34, self.report)
        for change, error in [({"body": self.report + " "}, "changed"),
                              ({"issue_url": original["issue_url"] + "0"}, "another PR")]:
            comments = iter((original, {**original, **change}))
            diff = ci_scope.Diff(self.files, {"."})
            with self.subTest(error=error), patch.object(ci_scope, "commit", return_value=BASE), \
                    patch.object(ci_scope, "proposed_changes", return_value=diff), \
                    self.assertRaisesRegex(ValueError, error):
                pr_certificate.collect(REPO, 7, HEAD, BASE, merge=MERGE, checked={"."},
                                       fetch=lambda path: self.pr if path == PULL else next(comments))

    def test_repeated_comment(self):
        self.attach(11, self.report)
        self.attach(11, self.report)
        with self.assertRaisesRegex(ValueError, "once"):
            self.collect()

    def test_receipt_keeps_original_and_separates_revisions(self):
        with tempfile.TemporaryDirectory() as temp:
            summary = Path(temp) / "summary"
            env = dict(GITHUB_REPOSITORY=REPO, PR_NUMBER="7", PR_HEAD=HEAD, PR_BASE=BASE,
                       GITHUB_SHA="f"*40, RUNNER_TEMP=temp, GITHUB_STEP_SUMMARY=str(summary),
                       CI_SCOPE='[".","papers/Tosatti-KAWA/QinBridge"]',
                       CI_RUNNERS='[{"package":"."},{"package":"papers/Tosatti-KAWA/QinBridge"}]')
            records = {"22": self.report, "23": separate(declarations=[OTHER_TARGET]),
                       "24": self.report.replace(TARGET, OTHER_TARGET),
                       "25": separate(package="[spoof](https:evil)")}
            claims = [OTHER_TARGET, TARGET]
            parsed = pr_certificate.check_coverage({"main", BRIDGE}, claims, records.values(), HEAD)
            with patch.dict(os.environ, env), patch.object(pr_certificate, "collect",
                                                            return_value=(records, claims, parsed)):
                self.assertEqual(pr_certificate.main(), 0)
            receipt = summary.read_text()
            for value in [HEAD, BASE, "f"*40, "#issuecomment-22"]:
                self.assertIn(value, receipt)
            self.assertIn(f"passed for LeanGeometry, {BRIDGE} on test merge", receipt)
            self.assertIn("2 distinct declared main targets", receipt)
            self.assertIn("full diff for omissions", receipt)
            self.assertIn("cannot attest to upstream cache production", receipt)
            self.assertNotIn(REVIEW["claim"], receipt)
            _, first, package, second, unusual = receipt.split("[Record ")
            self.assertIn(TARGET, first)
            self.assertNotIn(OTHER_TARGET, first)
            self.assertIn(BRIDGE, package)
            self.assertIn(parsed[1]["log_sha256"], package)
            self.assertNotIn(OTHER_TARGET, package)
            self.assertIn(OTHER_TARGET, second)
            self.assertNotIn(TARGET, second)
            self.assertNotIn("spoof", unusual)
            self.assertNotIn("https:evil", receipt)
            self.assertNotIn("Writer", receipt)
            folder = Path(temp) / "pr-evidence"
            self.assertEqual((folder / "verification.md").read_text(), receipt)
            self.assertEqual((folder / "22.txt").read_text(), self.report)

    def test_oversize_summary_preserves_full_receipt_and_digest(self):
        with tempfile.TemporaryDirectory() as temp:
            summary = Path(temp) / "summary"
            env = dict(GITHUB_REPOSITORY=REPO, PR_NUMBER="7", PR_HEAD=HEAD, PR_BASE=BASE,
                       GITHUB_SHA=MERGE, RUNNER_TEMP=temp, GITHUB_STEP_SUMMARY=str(summary),
                       CI_SCOPE='["."]', CI_RUNNERS='[{"package":"."}]')
            records = {"1": self.report}
            reviews = pr_certificate.check_coverage({"main"}, [TARGET], records.values(), HEAD)
            with patch.dict(os.environ, env), patch.object(pr_certificate, "STEP_SUMMARY_BYTES", 800), \
                    patch.object(pr_certificate, "collect", return_value=(records, [TARGET], reviews)):
                self.assertEqual(pr_certificate.main(), 0)
            data = (Path(temp) / "pr-evidence/verification.md").read_bytes()
            self.assertGreater(len(data), 800)
            self.assertLess(len(summary.read_bytes()), 800)
            self.assertIn(TARGET.encode(), data)
            self.assertIn(hashlib.sha256(data).hexdigest(), summary.read_text())

    def test_missing_or_foreign_link(self):
        with self.assertRaisesRegex(ValueError, "main"):
            self.collect()
        comment = self.attach(11, self.report)
        comment["issue_url"] += "0"
        with self.assertRaisesRegex(ValueError, "another PR"):
            self.collect()
        self.pr["body"] = self.pr["body"].replace("github.com", "example.org")
        with self.assertRaisesRegex(ValueError, "this PR"):
            self.collect()

    def test_stale_malformed_or_partial_report(self):
        comment = self.attach(11, "")
        for report in (self.report.replace(HEAD, BASE), "NOT READY", self.report.partition("```text")[0],
                       self.report + "\n" + self.report, separate(package="main")):
            comment["body"] = report
            with self.subTest(report=report[:60]), self.assertRaises(ValueError):
                self.collect()

    def test_mismatched_or_unexpected_axioms(self):
        comment = self.attach(11, "")
        for change in (("Checked 5 declarations", "No audit"),
                       ("hasDensityAt' depends", "other' depends"),
                       ("Axioms [propext]", "Axioms [sorryAx]"),
                       ("axioms: [propext]", "axioms: [extra]")):
            comment["body"] = self.report.replace(*change)
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "axiom"):
                self.collect()

    def test_missing_signature_or_multiple_audits(self):
        comment = self.attach(11, "")
        signature = "theorem LeanGeometry.GMT.HasUnitTangentAt.hasDensityAt : True\n"
        audit = "Checked 5 declarations (2 private) in 1 modules. Axioms [propext]"
        for report in (self.report.replace(signature, ""),
                       self.report.replace(audit, audit + "\n" + audit.replace("propext", "sorryAx"))):
            self.assertNotEqual(report, self.report)
            comment["body"] = report
            with self.subTest(report=report), self.assertRaises(ValueError):
                self.collect()

    def test_invalid_separate_evidence(self):
        self.files = {OTHER: "M"}
        comment = self.attach(12, "")
        for change in (dict(revision=BASE), dict(verdict="pending"), dict(reviewer="writer"),
                       dict(client=""), dict(build="failed"), dict(tests="not run"), dict(axioms="N/A")):
            comment["body"] = separate(**change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.collect()

    def test_rejects_wrong_comment_identity(self):
        comment = self.attach(11, self.report)
        comment["id"] = 12
        with self.assertRaisesRegex(ValueError, "another PR"):
            self.collect()


if __name__ == "__main__":
    unittest.main()
