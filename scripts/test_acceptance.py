"""Regression checks for the main-library certificate. Run with unittest discover."""

from contextlib import redirect_stdout, redirect_stderr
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
        self.review = dict(
            revision="a" * 40, claim="Density one at the given point", source="Test specification",
            author="Writer", reviewer="Reader", comparison="Tested density, no existence claim.",
            verdict="pass", module="LeanGeometry.GMT.Rectifiable.Density",
            declarations=["LeanGeometry.GMT.HasUnitTangentAt.hasDensityAt"],
        )
        self.calls = []
        self.name = self.review["declarations"][0]
        self.audit = "Checked 5 declarations (2 private) in 1 modules. Axioms [propext]"
        self.signature = f"theorem {self.name}.{{u_1}} : ∀ {{X : Type u_1}} (x : X),\n  x = x"
        self.axioms = f"'{self.name}' does not depend on any axioms"
        self.client = self.signature + "\n" + self.axioms

    def issue(self, fail=None, dirty=False, audit=None, client=None, **changes):
        def run(*command, source=None):
            self.calls.append((command, source))
            if command == fail or (fail == "client" and source is not None):
                raise ValueError("failed")
            if command[:2] == ("git", "rev-parse"):
                return "a" * 40
            if command[:2] == ("git", "status"):
                return " M changed.lean" if dirty and len(self.calls) > 2 else ""
            if command == acceptance.CHECKS[-1]:
                return self.audit if audit is None else audit
            if source is not None:
                return self.client if client is None else client
            return "sample output"

        with tempfile.TemporaryDirectory() as d, patch.object(acceptance, "run", run):
            path = Path(d) / "review.json"
            path.write_text(json.dumps({**self.review, **changes}))
            out = StringIO()
            with redirect_stdout(out), redirect_stderr(StringIO()):
                code = acceptance.main([str(path)])
            self.assertEqual(code == 0, "**READY FOR FORMAL ACCEPTANCE**" in out.getvalue())
            self.assertEqual(code != 0, "**NOT READY**" in out.getvalue())
            return code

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

    def test_wrapped_axiom_lists(self):
        client = (f"{self.signature}\n'{self.name}' depends on axioms: "
                  "[propext,\n Classical.choice,\n Quot.sound]")
        self.assertEqual(self.issue(client=client), 0)
        self.assertNotEqual(self.issue(client=client.replace("Classical.choice", "sorryAx")), 0)

    def test_lean_output_pairs_each_signature_with_its_axioms(self):
        first, second = "LeanGeometry.Surface", "LeanGeometry.Surface.x"
        structure = (f"structure {first}.{{u}} (M : Type u) : Type u\nnumber of parameters: 1\n"
                     f"fields:\n  {second} : M\n'{first}' does not depend on any axioms")
        field = (f"@[reducible, expose] def {second}.{{u}} : {{M : Type u}} → Surface M → M\n"
                 f"'{second}' depends on axioms: [propext]")
        self.assertEqual(self.issue(declarations=[first, second], client=structure + "\n" + field), 0)
        self.assertNotEqual(self.issue(declarations=[first, second],
                                       client=structure + "\n" + field.replace(second, first, 1)), 0)


if __name__ == "__main__":
    unittest.main()
