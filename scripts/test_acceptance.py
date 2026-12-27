"""Regression checks for the main-library certificate. Run with unittest discover."""

from contextlib import nullcontext, redirect_stdout, redirect_stderr
from io import StringIO
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import acceptance
else:
    import acceptance


class CertificateTests(unittest.TestCase):
    def setUp(self):
        # Producer bytes and the full CLI path have separate integration tests.
        self.enterContext(patch.object(acceptance.production(), "verified_build",
                                      side_effect=lambda *args: nullcontext({})))
        self.review = dict(
            revision="a" * 40, claim="Density one at the given point", source="Test specification",
            author="Writer", reviewer="Reader", comparison="Tested density, no existence claim.",
            verdict="pass", module="LeanGeometry.GMT.Rectifiable.Density",
            declarations=["LeanGeometry.GMT.HasUnitTangentAt.hasDensityAt"],
        )
        self.calls = []
        self.name = self.review["declarations"][0]
        self.audit = "Checked 5 declarations (2 private) in 1 modules. Axioms [propext]"
        self.owner = f"Provider {self.name} {self.review['module']}"
        self.signature = f"{self.owner}\ntheorem {self.name}.{{u_1}} : ∀ {{X : Type u_1}} (x : X),\n  x = x"
        self.axioms = f"'{self.name}' does not depend on any axioms"
        self.client = self.signature + "\n" + self.axioms
        other = "LeanGeometry.GMT.Varifold.weight_apply"
        second = dict(self.review, claim="Weight on a set", reviewer="Reader B",
                      comparison="Checked weight evaluation.", module="LeanGeometry.GMT.Varifold.Basic",
                      declarations=[other])
        self.reviews = [self.review, second]
        self.clients = [self.client, self.client.replace(self.name, other).replace(
            self.review["module"], second["module"])]

    def runner(self, clients=None, *, fail=None, dirty=False, moved=False, audit=None,
               change_with_remaining=0):
        remaining = list(self.clients if clients is None else clients)
        self.calls.clear()

        def run(*command, source=None, env=None):
            self.calls.append((command, source))
            if command == fail or (fail == "client" and source is not None):
                raise ValueError("failed")
            if command[:2] == ("git", "rev-parse"):
                return "b" * 40 if moved and len(remaining) == change_with_remaining else "a" * 40
            if command[:2] == ("git", "status"):
                return " M changed.lean" if dirty and len(remaining) == change_with_remaining else ""
            if command == acceptance.CHECKS[-1]:
                return self.audit if audit is None else audit
            if source is not None:
                return remaining.pop(0)
            return "sample output"

        return run

    def issue(self, fail=None, dirty=False, audit=None, client=None, **changes):
        run = self.runner([self.client if client is None else client], fail=fail, dirty=dirty, audit=audit)
        with tempfile.TemporaryDirectory() as d, patch.object(acceptance, "run", run):
            path = Path(d) / "review.json"
            path.write_text(json.dumps({**self.review, **changes}))
            out = StringIO()
            with redirect_stdout(out), redirect_stderr(StringIO()):
                code = acceptance.main(["--provenance", d, str(path)])
            self.assertEqual(code == 0, "**READY FOR FORMAL ACCEPTANCE**" in out.getvalue())
            self.assertEqual(code != 0, "**NOT READY**" in out.getvalue())
            return code

    def issue_batch(self, output, documents=None, **options):
        args = ["--provenance", str(output.parent), "--batch", str(output)]
        if documents is None:
            documents = map(json.dumps, self.reviews)
        for index, document in enumerate(documents, 1):
            path = output.parent / f"review-{index}.json"
            path.write_text(document)
            args.append(str(path))
        with patch.object(acceptance, "run", self.runner(**options)), redirect_stdout(StringIO()) as out, \
                redirect_stderr(StringIO()):
            code = acceptance.main(args)
        if code:
            self.assertIn("**NOT READY**", out.getvalue())
            self.assertNotIn("**READY FOR FORMAL ACCEPTANCE**", out.getvalue())
        return code

    def assert_batch_calls(self):
        self.assertEqual([cmd for cmd, _ in self.calls if cmd in acceptance.CHECKS],
                         list(acceptance.CHECKS))
        self.assertEqual([src for _, src in self.calls if src is not None],
                         [acceptance.public_client(r["module"], r["declarations"]) for r in self.reviews])

    def test_batch_shares_only_repository_checks(self):
        with patch.object(acceptance, "run", self.runner()), redirect_stderr(StringIO()):
            reports = acceptance.certificates(self.reviews)
        self.assert_batch_calls()
        for review, client, report in zip(self.reviews, self.clients, reports, strict=True):
            parsed = acceptance.parse_certificate(report, review["revision"])
            self.assertEqual({key: parsed[key] for key in review}, review)
            self.assertEqual(parsed["client_output"], client)

        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp) / "reports"
            self.assertEqual(self.issue_batch(output), 0)
            self.assert_batch_calls()
            self.assertEqual({p.name: p.read_text() for p in output.iterdir()},
                             {"1.md": reports[0] + "\n", "2.md": reports[1] + "\n"})

    def test_batch_preflight(self):
        for reviews in ([], [self.review, dict(self.reviews[1], verdict="pending")],
                        [self.review, dict(self.reviews[1], package="examples/starter")],
                        [self.review, dict(self.reviews[1], revision="b" * 40)]):
            with self.subTest(reviews=reviews), patch.object(acceptance, "run", self.runner()):
                with self.assertRaises(ValueError):
                    acceptance.certificates(reviews)
                self.assertFalse(any(cmd in acceptance.CHECKS or src for cmd, src in self.calls))

    def test_batch_rejects_partial_results(self):
        for failure in (dict(fail=acceptance.CHECKS[2]), dict(clients=[self.client, "truncated"]),
                        dict(moved=True), dict(dirty=True)):
            with self.subTest(failure=failure), tempfile.TemporaryDirectory() as temp:
                output = Path(temp) / "reports"
                self.assertNotEqual(self.issue_batch(output, **failure), 0)
                self.assertFalse(output.exists())

    def test_batch_stops_between_clients_if_checkout_changes(self):
        for change in (dict(moved=True), dict(dirty=True)):
            with self.subTest(change=change), tempfile.TemporaryDirectory() as temp:
                output = Path(temp) / "reports"
                self.assertNotEqual(self.issue_batch(output, change_with_remaining=1, **change), 0)
                self.assertFalse(output.exists())
                self.assertEqual(sum(src is not None for _, src in self.calls), 1)

    def test_batch_rejects_duplicate_verdict(self):
        first, second = map(json.dumps, self.reviews)
        ambiguous = '{"verdict": "pending", ' + second[1:]
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp) / "reports"
            self.assertNotEqual(self.issue_batch(output, [first, ambiguous]), 0)
            self.assertFalse(output.exists())
            self.assertFalse(self.calls)

    def test_batch_second_write_failure(self):
        write = Path.write_text

        def fail_second(path, *args, **kwargs):
            if path.name == "2.md":
                self.assertFalse(output.exists())
                raise OSError("disk full")
            return write(path, *args, **kwargs)

        with tempfile.TemporaryDirectory() as temp, patch.object(Path, "write_text", fail_second):
            output = Path(temp) / "reports"
            self.assertNotEqual(self.issue_batch(output), 0)
            self.assert_batch_calls()
            self.assertFalse(output.exists())

    def test_batch_preserves_existing_directory(self):
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp) / "reports"
            output.mkdir()
            (output / "1.md").write_text("previous report")
            self.assertNotEqual(self.issue_batch(output), 0)
            self.assertEqual({p.name: p.read_text() for p in output.iterdir()}, {"1.md": "previous report"})

    def test_complete_review(self):
        self.assertEqual(self.issue(), 0)
        self.assertEqual([c[0] for c in self.calls[2:-3]], list(acceptance.CHECKS))
        self.assertIn("import " + self.review["module"], self.calls[-3][1])
        for check in ("assert_no_sorry ", "#print axioms ", "#print sig "):
            self.assertIn(check + self.review["declarations"][0], self.calls[-3][1])

    def test_incomplete_evidence(self):
        for bad in (dict(reviewer="writer"), dict(reviewer="Ｗｒｉｔｅｒ"), dict(reviewer="Wri\u200bter"),
                    dict(author="Alice Smith", reviewer="Alice  Smith"),
                    dict(revision="b" * 40), dict(verdict="pending"),
                    dict(source="<source>"), dict(comparison=""), dict(declarations=[]),
                    dict(declarations=["LeanGeometry.a\n#eval 1"]), dict(module="Mathlib"),
                    dict(module="LeanGeometry.MissingSource"), dict(dirty=True)):
            with self.subTest(bad=bad):
                self.assertNotEqual(self.issue(**bad), 0)

    def test_only_the_advertised_import_is_public(self):
        self.assertEqual(self.issue(), 0)
        probe = self.calls[-3][1]
        self.assertIn("public import " + self.review["module"], probe)
        self.assertNotIn("public import Mathlib", probe)
        self.assertIn("setExporting true", probe)
        self.assertIn("env.find?", probe)

    def test_check_defining_module_for_every_target(self):
        for owner in ("", "LeanGeometry", "Provider Other LeanGeometry", self.owner + "\n" + self.owner,
                      f"Provider {self.name} LeanGeometryExtra.Fake"):
            with self.subTest(owner=owner):
                self.assertNotEqual(self.issue(client=self.client.replace(self.owner, owner)), 0)
        displaced = f"theorem {self.name} :\n{self.owner}\n{self.axioms}"
        self.assertNotEqual(self.issue(client=displaced), 0)
        for modifier in ("unsafe", "partial", "meta"):
            self.assertNotEqual(self.issue(client=self.client.replace("theorem ", modifier+" def ")), 0)
        for bad in (None, [], {"Other.name": self.review["module"]}, {self.name: "Invalid\n#eval 1"},
                    {self.name: "LeanGeometry._foo"}, {self.name: "LeanGeometry.Missing"},
                    {self.name: "Mathlib.Init"}):
            with self.subTest(providers=bad):
                self.assertNotEqual(self.issue(providers=bad), 0)
        for bad in ("_root_.X", "_private.X", "_", "X..Y", "X\n#eval 1", "A.-"):
            with self.assertRaises(ValueError):
                acceptance.validate_declarations([bad])
        with self.assertRaises(ValueError):
            acceptance.validate_declarations([self.name, self.name])
        acceptance.validate_declarations(["X.a₂", "X.ab'"])

    def test_failed_checks(self):
        for command in (*acceptance.CHECKS, "client"):
            with self.subTest(command=command):
                self.assertNotEqual(self.issue(fail=command), 0)

    def test_successful_commands_with_incomplete_output(self):
        for audit in ("", "ok", self.audit + "\n" + self.audit.replace("propext", "sorryAx")):
            with self.subTest(audit=audit):
                self.assertNotEqual(self.issue(audit=audit), 0)
        for client in ("", self.axioms, self.signature, self.client.replace(self.name, "Other", 1),
                       f"'{self.name}' depends on axioms: [sorryAx\n" + self.client,
                       self.signature + "\n" + self.client, self.client + "\n" + self.signature,
                       f"theorem {self.name} :\n{self.axioms}",
                       f"theorem {self.name} (x : Nat)\n{self.axioms}"):
            with self.subTest(client=client):
                self.assertNotEqual(self.issue(client=client), 0)

    def test_audit_counts_and_local_axiom_subset(self):
        self.assertNotEqual(self.issue(audit=self.audit.replace("2 private", "6 private")), 0)
        self.assertNotEqual(self.issue(audit=self.audit.replace("2 private", "5 private")), 0)
        client = self.client.replace(self.axioms, f"'{self.name}' depends on axioms: [propext]")
        self.assertEqual(self.issue(client=client), 0)
        self.assertNotEqual(self.issue(client=client, audit=self.audit.replace("[propext]", "[]")), 0)

    def test_public_inventory_is_shared_across_a_batch(self):
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp) / "reports"
            audit = "Checked 5 declarations (4 private) in 2 modules. Axioms [propext]"
            self.assertNotEqual(self.issue_batch(output, audit=audit), 0)
            self.assertFalse(output.exists())

    def test_batch_consistency_before_publication(self):
        documents = [json.dumps(self.review), json.dumps(dict(self.review, reviewer="Reader B"))]
        for client, passed in [
            (self.client, True),
            (self.client.replace("x = x", "False"), False),
            (self.client.replace(self.axioms, f"'{self.name}' depends on axioms: [propext]"), False),
            (self.client.replace(self.owner, f"Provider {self.name} LeanGeometry"), False),
        ]:
            with self.subTest(client=client), tempfile.TemporaryDirectory() as temp:
                output = Path(temp) / "reports"
                code = self.issue_batch(output, documents, clients=[self.client, client])
                self.assertEqual(code == 0, passed)
                self.assertEqual(output.exists(), passed)

    def test_wrapped_axiom_lists(self):
        client = (f"{self.signature}\n'{self.name}' depends on axioms: "
                  "[propext,\n Classical.choice,\n Quot.sound]")
        audit = self.audit.replace("[propext]", "[propext, Classical.choice, Quot.sound]")
        self.assertEqual(self.issue(client=client, audit=audit), 0)
        self.assertNotEqual(self.issue(client=client.replace("Classical.choice", "sorryAx"), audit=audit), 0)

    def test_lean_output_pairs_each_signature_with_its_axioms(self):
        first, second = "LeanGeometry.Surface", "LeanGeometry.Surface.x"
        structure = (f"Provider {first} LeanGeometry\nProvider {second} LeanGeometry\n"
                     f"structure {first}.{{u}} (M : Type u) : Type u\nnumber of parameters: 1\n"
                     f"fields:\n  {second} : M\n'{first}' does not depend on any axioms")
        field = (f"@[reducible, expose] def {second}.{{u}} : {{M : Type u}} → Surface M → M\n"
                 f"'{second}' depends on axioms: [propext]")
        self.assertEqual(self.issue(declarations=[first, second], client=structure + "\n" + field), 0)
        self.assertNotEqual(self.issue(declarations=[first, second], client=structure + "\n" + field,
                                       audit=self.audit.replace("2 private", "4 private")), 0)
        self.assertNotEqual(self.issue(declarations=[first, second],
                                       client=structure + "\n" + field.replace(second, first, 1)), 0)


if __name__ == "__main__":
    unittest.main()
