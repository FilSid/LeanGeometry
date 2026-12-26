"""Regression controls for upstream samples. No Lake checkout is needed."""

import json
from pathlib import Path
import tempfile
import unittest

if __package__:
    from . import check_samples
else:
    import check_samples


class SampleTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        (self.root / "docs").mkdir()
        (self.root / "test").mkdir()
        self.client = self.root / "test/Client.lean"
        application = "(basis h).deriv"
        self.text = f"  {application}\nassert_no_sorry Up.basis\n"
        self.client.write_text(self.text)
        sample = {"file": "test/Client.lean", "line": 1, "application": application}
        self.endpoints = [
            {"module": "A", "declaration": "Up.basis", "sample": dict(sample, assertion_line=2)},
            {"module": "B", "declaration": "HasDerivAt.deriv", "sample": sample},
        ]
        self.index = {
            "project": {"phase_results": {"upstream_reuse": ["Up.basis", "HasDerivAt.deriv"]}},
            "adopted": [{"endpoints": self.endpoints, "historical_endpoints": [{"snapshot": "old"}]}],
        }
        self.artifact = self.root / ".lake/build/lib/lean/Client.ilean"
        self.artifact.parent.mkdir(parents=True)
        self.uses = [[0, 3, 0, 8, "_example"], [1, 16, 1, 24]]
        self.data = {
            "module": "Client",
            "references": {
                '{"c":{"m":"A","n":"Up.basis"}}': {"usages": self.uses},
                '{"c":{"m":"B","n":"HasDerivAt.deriv"}}': {"usages": [[0, 11, 0, 17]]},
            },
        }

    def check(self, *, built=True):
        (self.root / "docs/upstreams.json").write_text(json.dumps(self.index))
        if built:
            self.artifact.write_text(json.dumps(self.data))
        return check_samples.check(self.root, built=built)

    def test_shared_line_short_name_and_field_notation(self):
        self.assertEqual(self.check(built=False), 2)
        self.assertEqual(self.check(), 2)

    def test_moved_removed_duplicated_and_commented_examples(self):
        for text in ("\n" + self.text, "", self.text * 2, "--" + self.text):
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, "Client.lean:1"):
                self.client.write_text(text)
                self.check(built=False)

    def test_stale_assertion(self):
        self.endpoints[0]["sample"]["assertion_line"] = 1
        with self.assertRaisesRegex(ValueError, "assert_no_sorry"):
            self.check(built=False)

    def test_wrong_provider_even_when_text_matches(self):
        self.endpoints[0]["module"] = "Other"
        with self.assertRaisesRegex(ValueError, "Up.basis from Other"):
            self.check()

    def test_wrong_location_or_missing_assertion_reference(self):
        for row in ([1, 3, 1, 8], [0, 11, 0, 17]):
            self.uses[0] = row
            with self.subTest(row=row), self.assertRaisesRegex(ValueError, "Client.lean:1"):
                self.check()
        self.uses[:] = [[0, 3, 0, 8]]
        with self.assertRaisesRegex(ValueError, "Client.lean:2"):
            self.check()

    def test_missing_or_unrelated_artifact(self):
        self.check(built=False)
        with self.assertRaises(FileNotFoundError):
            check_samples.check(self.root, built=True)
        self.data["module"] = "Other"
        with self.assertRaisesRegex(ValueError, "wrong client module"):
            self.check()

    def test_regularity_reference_at_an_existing_unrelated_line(self):
        record = dict(public_entry="Lib", regularity_implementation="Lib.lean#L1-L1",
                      regularity_test="test/Client.lean#L2-L4")
        name = "CovariantDerivative.trivial_contMDiff"
        def client(path):
            if path.name == "Lib.lean":
                return ["instance (priority := 900) trivial_contMDiff :"], {}
            return ["import Lib", f"assert_no_sorry {name}",
                    "[NontriviallyNormedField 𝕜] [IsManifold I 1 M] CovariantDerivative.trivial X",
                    "inferInstance"], {("Lib", name): [[1, 16, 1, 16 + len(name)]]}
        check_samples.check_regularity(record, client, True)
        record["regularity_test"] = "test/Client.lean#L1-L4"
        with self.assertRaisesRegex(ValueError, "general-field"):
            check_samples.check_regularity(record, client, False)
        del record["regularity_test"]
        with self.assertRaisesRegex(ValueError, "missing"):
            check_samples.check_regularity(record, client, False)

    def test_missing_or_duplicated_endpoint(self):
        self.endpoints.pop()
        with self.assertRaisesRegex(ValueError, "Missing active endpoints"):
            self.check(built=False)
        self.endpoints.append(self.endpoints[0])
        with self.assertRaisesRegex(ValueError, "duplicate endpoint"):
            self.check(built=False)


if __name__ == "__main__":
    unittest.main()
