"""Package retirements through real Git histories and both offline evidence readers."""

from contextlib import chdir, redirect_stdout
from hashlib import sha256
from io import StringIO
import json
import os
import subprocess
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

if __package__:
    from . import check_contribution, ci_scope, pr_certificate, preflight_pr_diff, retirement, test_pr_diff
    from .test_pr_diff import HEAD, MAIN, REVIEW, TARGET, git, main_report, make_report
else:
    import check_contribution
    import ci_scope
    import pr_certificate
    import preflight_pr_diff
    import retirement
    import test_pr_diff
    from test_pr_diff import HEAD, MAIN, REVIEW, TARGET, git, main_report, make_report


LEDGER = "docs/package-retirements.json"
OPENGA, QIN = "compat/openga", "compat/qin"
KAWA, BRIDGE = ci_scope.KAWA, ci_scope.BRIDGE
COMPAT = {
    OPENGA: ("OpenGACompat", "external/openga", "OpenGALib"),
    QIN: ("QinCompat", "external/differential-geometry", "DifferentialGeometry"),
}
PAPERS = {KAWA: ("KAWANegative", "axioms.tsv"), BRIDGE: ("KawaQin", "qin-axioms.tsv")}
MODULE = MAIN.removesuffix(".lean").replace("/", ".")


def dependencies(files, retired):
    config = ('name = "LeanGeometry"\ndefaultTargets = ["LeanGeometry"]\n'
              'testDriver = "LeanGeometryTests"\n[[lean_lib]]\nname = "LeanGeometry"\n'
              '[[lean_lib]]\nname = "LeanGeometryTests"\nsrcDir = "test"\n')
    lock = []
    for pkg, (old, dest, new) in COMPAT.items():
        name, path = (new, dest) if pkg in retired else (old, pkg)
        config += f'[[require]]\nname = "{name}"\npath = "{path}"\n'
        lock.append(dict(name=name, type="path", dir=path))
    files["lakefile.toml"] = config
    files["lake-manifest.json"] = json.dumps(dict(packages=lock))


def active_packages():
    files = {
        "LeanGeometry.lean": "import LeanGeometry.Basic\n",
        "LeanGeometry/Basic.lean": "def LeanGeometry.basic := 1\n",
        "test/LeanGeometryTests.lean": "import LeanGeometryTests.Basic\n",
        "test/LeanGeometryTests/Basic.lean": "import LeanGeometry\n#check LeanGeometry.basic\n",
        "test/independent/LibraryAxioms.lean": "import LeanGeometry\n#print axioms LeanGeometry.basic\n",
    }
    dependencies(files, ())
    for pkg, (name, _, _) in COMPAT.items():
        files[pkg + "/lakefile.lean"] = (f"import Lake\nopen Lake DSL\npackage {name}\n"
                                         f"lean_lib {name} where\n  roots := #[{chr(96)}{name}.Live]\n")
        files[pkg + "/prepare.py"] = 'print("prepare")\n'
        files[pkg + "/module.patch"] = "--- a/Live.lean\n+++ b/Live.lean\n@@ -1 +1 @@\n-import X\n+import Y\n"
    for pkg, (module, table) in PAPERS.items():
        files[pkg + "/lakefile.toml"] = f'name = "{module}"\n'
        # Generated public names can occur in both historical inventories.
        files[pkg + "/" + module + ".lean"] = "theorem KAWA.old : True := True.intro\n"
        files[pkg + "/checks/client.txt"] = f"import {module}\n#check KAWA.old\n"
        files[KAWA + "/docs/" + table] = ("module\tdeclaration\tvisibility\taxioms\n"
                                        f"{module}\tKAWA.old\tpublic\t[]\n")
        files[KAWA + "/docs/" + table.replace("axioms", "edges")] = "declaration\tuses\nKAWA.old\tTrue\n"
    return files


def log_for(head, package, entry):
    lines = [f"Revision {head}", f"Package {package}", "Retirement " + retirement.digest(entry)]
    for field, argv in retirement.commands(entry).items():
        lines.append("$ " + " ".join(argv))
        if field == "axioms":
            name = entry["probe"].partition("::")[2]
            for module in entry["modules"]:
                lines.extend([f"Module {module} (1 declarations)", "  " + name])
            count = len(entry["modules"])
            lines.append(f"Checked {count} declarations (0 private) in {count} modules. Axioms [propext]")
        lines.append("Exit 0")
    return ("\n".join(lines) + "\n").encode()


def reports_for(head, entries):
    reports = {}
    review = dict(REVIEW, revision=head)
    for package, entry in entries.items():
        commands = {field: dict(command=" ".join(argv), exit=0)
                    for field, argv in retirement.commands(entry).items()}
        commands["axioms"]["used"] = ["propext"]
        reports[package] = make_report(review, package, log=log_for(head, package, entry),
                                       retirement=retirement.digest(entry), **commands)
        dest = entry["destination"]
        reports[dest] = (main_report().replace(HEAD, head) if dest == "main" else
                         make_report(review, dest, log=log_for(head, dest, entry), **commands))
    return reports


class History(unittest.TestCase):
    """Shared temporary repository. Build all snapshots without touching the checkout."""

    def setUp(self):
        self.history = test_pr_diff.GitDiffTests()
        self.addCleanup(self.history.doCleanups)
        self.history.setUp()
        self.blobs = {}
        self.original = active_packages()
        self.base = self.snapshot(self.original, self.history.base)
        git("update-ref", "refs/heads/main", self.base)

    def snapshot(self, files, *parents):
        records = []
        for path, text in files.items():
            if text not in self.blobs:
                self.blobs[text] = git("hash-object", "-w", "--stdin", data=text.encode())
            records.append(f"100644 {self.blobs[text]}\t{path}\0")
        git("read-tree", "--empty")
        git("update-index", "-z", "--index-info", data="".join(records).encode())
        args = [arg for parent in parents for arg in ("-p", parent)]
        return git("commit-tree", git("write-tree"), *args, "-m", "fixture")

    def plan(self, *packages):
        files = self.original.copy()
        dependencies(files, packages)
        entries = {}
        for pkg in packages:
            if pkg in COMPAT:
                _, dest, label = COMPAT[pkg]
                module = label + ".Live"
                target = label + ".live"
                files[dest + "/lakefile.toml"] = (f'name = "{label}"\n[[lean_lib]]\n'
                                                  f'name = "{label}"\nroots = ["{module}"]\n')
                files[f"{dest}/{label}/Live.lean"] = f"theorem {target} : True := True.intro\n"
                inputs = [pkg + "/prepare.py", pkg + "/module.patch"]
                del files[pkg + "/lakefile.lean"]
                declarations = {}
            else:
                label, table = PAPERS[pkg]
                dest, module, target = "main", MODULE, TARGET
                if MAIN not in files:
                    files["LeanGeometry.lean"] += f"import {module}\n"
                    files[MAIN] = f"theorem {target} : True := True.intro\n"
                inputs = [f"{pkg}/{label}.lean", pkg + "/checks/client.txt"]
                declarations = {f"{label}::KAWA.old": target}
                del files[pkg + "/lakefile.toml"]
                del files[KAWA + "/docs/" + table]
            for path in inputs:
                del files[path]
            test, client = "LeanGeometryTests." + label, f"test/independent/{label}.lean"
            files["test/LeanGeometryTests.lean"] += f"import {test}\n"
            files[f"test/LeanGeometryTests/{label}.lean"] = f"import {module}\n#check {target}\nexample := {target}\n"
            files[client] = f"import {module}\nimport Mathlib.Util.AssertNoSorry\n#check {target}\nexample : True := {target}\n"
            entries[pkg] = dict(source=self.base, destination=dest, modules=[module],
                                probe=module + "::" + target,
                                files={p: test if p.endswith(".txt") else module for p in inputs},
                                declarations=declarations,
                                tests=[test], client=client)
        return files, entries

    def propose(self, files, entries):
        if entries is not None:
            files = {**files, LEDGER: json.dumps(entries)}
        head = self.snapshot(files, self.base)
        merge = git("commit-tree", git("write-tree"), "-p", self.base, "-p", head, "-m", "test merge")
        return head, merge

    def scope(self, head, merge, event):
        git("update-ref", "--no-deref", "HEAD", merge)
        try:
            return ci_scope.scope(event, self.base, merge, head if event == "pull_request" else None)
        finally:
            git("symbolic-ref", "HEAD", "refs/heads/main")


class RetirementTests(History):
    def test_registration_cannot_disappear_behind_a_surviving_directory(self):
        for path in ("lakefile.toml", "lake-manifest.json", BRIDGE + "/KawaQin.lean"):
            with self.subTest(path=path):
                files = self.original.copy()
                if path.endswith(".lean"):
                    del files[path]
                else:
                    files[path] = files[path].replace("compat/qin", "placeholder")
                head, _ = self.propose(files, None)
                with self.assertRaises(ValueError):
                    ci_scope.proposed_changes(self.base, head)
        head, merge = self.propose(self.original, {BRIDGE: {}})
        git("update-ref", "--no-deref", "HEAD", merge)
        with self.assertRaises(ValueError):
            ci_scope.scope("push", "0" * 40, merge, None)

    def test_registration_comments_and_copied_exercises_do_not_count(self):
        files, entries = self.plan(BRIDGE)
        driver = "test/LeanGeometryTests.lean"
        for path, text in [
            (driver, "/-\n" + files[driver] + "-/\n"),
            (entries[BRIDGE]["client"], files["test/LeanGeometryTests/KawaQin.lean"]),
        ]:
            head, _ = self.propose({**files, path: text}, entries)
            with self.subTest(path=path), self.assertRaises(ValueError):
                ci_scope.proposed_changes(self.base, head)

    def test_source_contract_and_test_merge_agree(self):
        files, entries = self.plan(QIN, BRIDGE)
        head, _ = self.propose(files, entries)
        tip = self.snapshot({**files, LEDGER: json.dumps(entries), MAIN: "def unrelated := 0\n"},
                            self.base, head)
        with self.assertRaisesRegex(ValueError, "inputs changed"):
            ci_scope.proposed_changes(self.base, head, merge=tip)
        tip = self.snapshot(self.original, self.base, head)
        with self.assertRaisesRegex(ValueError, "disagree"):
            ci_scope.proposed_changes(self.base, head, merge=tip)
        for bad in ["import LeanGeometry\n#check Nat\n", "/-\nimport " + MODULE + "\n#check " + TARGET + "\n-/"]:
            for path in (entries[BRIDGE]["client"], "test/LeanGeometryTests/KawaQin.lean"):
                with self.subTest(path=path, bad=bad):
                    tip, _ = self.propose({**files, path: bad}, entries)
                    with self.assertRaisesRegex(ValueError, "probe"):
                        ci_scope.proposed_changes(self.base, tip)
        # Deployed replacements remain obligations on later branches.
        self.base = head
        del files[MAIN]
        tip, _ = self.propose(files, entries)
        with self.assertRaisesRegex(ValueError, MAIN):
            ci_scope.proposed_changes(head, tip)

    def test_digest_claims_and_exact_audit_rows(self):
        files, entries = self.plan(BRIDGE)
        head, merge = self.propose(files, entries)
        entry = entries[BRIDGE]
        reports = reports_for(head, entries)
        group = "retirement/" + retirement.digest(entry)
        _, names, _ = self.history.collect(head, merge, checked={".", KAWA}, claims=[group],
                                           reports=reports.values(), fork="someone/fork")
        self.assertEqual(names, [TARGET])
        with self.assertRaises(ValueError):
            self.history.collect(head, merge, checked={".", KAWA}, claims=[group[:-1]],
                                 reports=reports.values())
        valid = log_for(head, BRIDGE, entry).decode().split("$ ")[-1].split("\n", 1)[1].split("Exit 0")[0]
        self.assertEqual(retirement.validate_audit(valid, entry), {"propext"})
        for output in (valid.replace(TARGET, "Other"), valid.replace("  " + TARGET + "\n", ""),
                       valid.replace("propext", "sorryAx"), valid.replace(MODULE, "LeanGeometry.Other"),
                       valid.replace("1 declarations", "2 declarations").replace(TARGET, TARGET + "\n  " + TARGET)):
            with self.subTest(output=output), self.assertRaises(ValueError):
                retirement.validate_audit(output, entry)

    def test_overlapping_retirement_tokens_require_both_packages(self):
        files, entries = self.plan(KAWA, BRIDGE)
        head, merge = self.propose(files, entries)
        tokens = ["retirement/" + retirement.digest(e) for e in entries.values()]
        reports = reports_for(head, entries)

        def verify(claims, records):
            return self.history.collect(head, merge, checked={"."}, claims=claims, reports=records)

        self.assertEqual(verify(tokens, reports.values())[1], [TARGET])
        with self.assertRaisesRegex(ValueError, "Duplicate claim"):
            verify(tokens + tokens[:1], reports.values())
        for package in (KAWA, BRIDGE):
            with self.subTest(package=package), self.assertRaisesRegex(ValueError, package):
                verify(tokens, [v for k, v in reports.items() if k != package])

        # A shared name must be supplied by a provider allowed for each old package.
        entries[BRIDGE]["modules"] = ["LeanGeometry.Other"]
        reports = reports_for(head, entries)
        with self.assertRaisesRegex(ValueError, "providers for " + BRIDGE):
            pr_certificate.check_coverage({"main"}, [TARGET], reports.values(), head, retirements=entries)

    def test_local_providers_match_each_physical_audit_row(self):
        files, entries = self.plan(BRIDGE)
        other = "LeanGeometry.Other"
        entry = entries[BRIDGE]
        entry["modules"].append(other)
        files["LeanGeometry/Other.lean"] = "def onlyOther := 0\n"
        head, _ = self.propose(files, entries)
        diff = ci_scope.proposed_changes(self.base, head)
        required = pr_certificate.evidence_scopes(diff)
        reports = reports_for(head, entries)
        root = self.history.root
        paper, log = root / "paper.md", root / "paper.log"
        direct, second = root / "direct.md", root / "second.md"
        direct.write_text(reports["main"])
        second.write_text(reports["main"].replace(MODULE, other))
        duplicate = log_for(head, BRIDGE, entry)

        def check(data, clients, *, local=False, reader=pr_certificate):
            log.write_bytes(data)
            paper.write_text(reports[BRIDGE].replace(sha256(duplicate).hexdigest(), sha256(data).hexdigest()))
            paths = [*clients, paper]
            texts = {p: p.read_text() for p in paths}
            if local:
                with redirect_stdout(StringIO()):
                    return check_contribution.check_reports(diff, head, required, paths, [TARGET], [log], False)
            return preflight_pr_diff.check_evidence(reader, diff, required, head, [TARGET], texts,
                                                    {paper: sha256(data).hexdigest()})

        # Both modules are registered but the target occurs in only one of them.
        single = duplicate.replace(f"Module {other} (1 declarations)\n  {TARGET}".encode(),
                                   f"Module {other} (1 declarations)\n  onlyOther".encode())
        for local in (True, False):
            check(single, [direct], local=local)
            for clients in ([second], [direct, second]):
                with self.subTest(local=local, clients=clients), self.assertRaisesRegex(ValueError, "provider mismatch"):
                    check(single, clients, local=local)
            # The same generated name in two modules needs both provider records.
            with self.assertRaisesRegex(ValueError, "provider mismatch"):
                check(duplicate, [direct], local=local)
            result = check(duplicate, [direct, second], local=local)
            if not local:
                self.assertEqual(result["individually_redundant_reports"], [])
        # Deployed readers check the logs without exposing the physical rows.
        pe = pr_certificate.package_evidence
        legacy = SimpleNamespace(check_coverage=pr_certificate.check_coverage, claim_keys=pr_certificate.claim_keys,
                                 package_evidence=SimpleNamespace(log_entries=pe.log_entries,
                                                                  check_log=pe.check_log))
        check(single, [direct], reader=legacy)
        result = check(duplicate, [direct, second], reader=legacy)
        self.assertEqual(len(result["individually_redundant_reports"]), 2)
        with patch.object(pe, "check_providers", side_effect=[None, ValueError("unrelated")]):
            with self.assertRaisesRegex(ValueError, "unrelated"):
                check(duplicate, [direct, second])

    def test_declared_roots_and_historical_names_cannot_shrink(self):
        files, entries = self.plan(QIN)
        suffix = QIN + "/lakefile.lean"
        self.base = self.snapshot({**self.original, suffix: self.original[suffix].replace(".Live", ".Old")},
                                  self.base)
        entries[QIN]["source"] = self.base
        head, _ = self.propose(files, entries)
        with self.assertRaisesRegex(ValueError, "historical root"):
            ci_scope.proposed_changes(self.base, head)
        files, entries = self.plan(BRIDGE)
        table = KAWA + "/docs/qin-axioms.tsv"
        self.base = self.snapshot({**self.original, table: self.original[table] + "Old\tOther\tpublic\t[]\n"},
                                  self.base)
        entries[BRIDGE]["source"] = self.base
        entries[BRIDGE]["declarations"]["Old::Other"] = TARGET
        head, _ = self.propose(files, entries)
        with self.assertRaisesRegex(ValueError, "collapse"):
            ci_scope.proposed_changes(self.base, head)

    def test_individual_and_simultaneous_retirements(self):
        for packages in ((OPENGA,), (QIN,), (BRIDGE,), (KAWA, BRIDGE), (OPENGA, QIN, KAWA, BRIDGE)):
            with self.subTest(packages=packages):
                files, entries = self.plan(*packages)
                head, merge = self.propose(files, entries)
                expected = ci_scope.ALL - set(packages)
                diff = ci_scope.proposed_changes(self.base, head, merge=merge)
                self.assertEqual(diff.projects, expected)
                self.assertEqual(diff.retirements, entries)
                self.assertEqual(self.scope(head, merge, "push"), expected)
                reports = reports_for(head, entries)
                claims = [TARGET] if "main" in reports else []
                required = pr_certificate.evidence_scopes(diff)
                self.assertEqual(required, reports.keys())
                records, names, reviews = self.history.collect(
                    head, merge, checked=expected, reports=reports.values(), claims=claims)
                self.assertEqual(list(records.values()), list(reports.values()))
                self.assertEqual(names, claims)
                self.assertEqual(len(reviews), len(required))

    def test_build_job_selects_validated_replacements(self):
        files, entries = self.plan(QIN, BRIDGE)
        head, merge = self.propose(files, entries)
        git("update-ref", "--no-deref", "HEAD", merge)
        for event, pr_head in (("pull_request", head), ("push", None)):
            with self.subTest(event=event), patch.object(retirement, "run") as run:
                ci_scope.verify_replacements(event, self.base, merge, pr_head)
                run.assert_called_once_with(entries)

    def test_trusted_paper_signal_matches_the_transition(self):
        output = self.history.root / "output"

        def check(base, head, merge, projects, expected):
            git("update-ref", "--no-deref", "HEAD", merge)
            for event in (("pull_request", "push") if head else ("push",)):
                output.write_text("")
                env = dict(os.environ, GITHUB_EVENT_NAME=event, BASE_SHA=base, GITHUB_SHA=merge,
                           PR_HEAD=head if event == "pull_request" else "", GITHUB_OUTPUT=str(output))
                raw = subprocess.check_output([sys.executable, "-B", ci_scope.__file__], env=env)
                self.assertEqual(json.loads(raw), projects)
                self.assertEqual(output.read_text(), f"paper_retirement={expected}\n")

        files, entries = self.plan(BRIDGE)
        head, merge = self.propose(files, entries)
        check(self.base, head, merge, [".", KAWA], "true")
        self.base = merge
        files[MAIN] += "def additional := 1\n"
        head, merge = self.propose(files, entries)
        check(self.base, head, merge, ["."], "false")
        check("0" * 40, None, merge, [".", KAWA], "true")

    def test_later_edits_check_current_contracts_without_replaying_the_move(self):
        files, entries = self.plan(BRIDGE)
        entry = entries[BRIDGE]
        entry["modules"].append("LeanGeometry.Internal")
        helper = "LeanGeometry/Internal.lean"
        files[helper] = "def auxiliary := 0\n"
        head, deployed = self.propose(files, entries)
        self.assertEqual(ci_scope.proposed_changes(self.base, head, merge=deployed).retirements, entries)
        self.base = deployed

        # Historical providers and the migration-only #check prefix can change.
        del files[helper]
        client, test = entry["client"], "test/LeanGeometryTests/KawaQin.lean"
        for path in (client, test):
            files[path] = files[path].replace(f"#check {TARGET}\n", "-- Exercise the result directly.\n")
        head, merge = self.propose(files, entries)
        diff = ci_scope.proposed_changes(self.base, head, merge=merge)
        self.assertEqual((diff.projects, diff.retirements), ({"."}, {}))
        git("update-ref", "--no-deref", "HEAD", merge)
        with patch.object(retirement, "run") as run:
            ci_scope.verify_replacements("pull_request", self.base, merge, head)
            ci_scope.verify_replacements("push", self.base, merge, None)
            run.assert_not_called()

        for path in (MAIN, client, test):
            tip, _ = self.propose({p: v for p, v in files.items() if p != path}, entries)
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, path):
                ci_scope.proposed_changes(self.base, tip)
        for registry in ({}, {BRIDGE: dict(entry, source=head)}):
            tip, _ = self.propose(files, registry)
            with self.assertRaisesRegex(ValueError, "remain intact"):
                ci_scope.proposed_changes(self.base, tip)
        for path in ("KawaQin.lean", "lakefile.toml", "lean-toolchain"):
            tip, _ = self.propose({**files, BRIDGE + "/" + path: "restored"}, entries)
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "still active"):
                ci_scope.proposed_changes(self.base, tip)

    def test_later_retirement_and_unavailable_push_predecessor(self):
        files, entries = self.plan(QIN, BRIDGE)
        _, self.base = self.propose(*self.plan(QIN))
        files[MAIN] += "def additional := 1\n"
        head, merge = self.propose(files, entries)
        git("update-ref", "--no-deref", "HEAD", merge)
        for event, pr_head in (("pull_request", head), ("push", None)):
            with self.subTest(event=event), patch.object(retirement, "run") as run:
                ci_scope.verify_replacements(event, self.base, merge, pr_head)
                run.assert_called_once_with({BRIDGE: entries[BRIDGE]})
        with patch.object(retirement, "run") as run:
            ci_scope.verify_replacements("push", "0" * 40, merge, None)
            run.assert_called_once_with(entries)

    def test_deployed_clients_still_need_distinct_exercises(self):
        files, entries = self.plan(QIN, BRIDGE)
        _, self.base = self.propose(files, entries)
        for entry in entries.values():
            client = entry["client"]
            test = "test/" + retirement.module_path(entry["tests"][0])
            module, name = entry["probe"].split("::")
            prefix = f"import {module}\n"
            for path, text in (
                (client, "-- placeholder\n"),
                (test, ""),
                (client, prefix + f"#check {name}\n"),
                (test, prefix + f"/- /- sample -/\nexample := {name}\n-/"),
                (client, prefix + '#eval "\n#guard true\n"'),
                (client, prefix + '#eval r#"a " quote\nexample : True := True.intro\n"#'),
                (test, prefix + '#eval r##"more "#\n#guard true\n"##'),
                (test, "-- copied client\n" + files[client]),
            ):
                with self.subTest(path=path, text=text):
                    tip, _ = self.propose({**files, path: text}, entries)
                    with self.assertRaisesRegex(ValueError, "exercise|Empty retirement input"):
                        ci_scope.proposed_changes(self.base, tip)
            # A missing push predecessor cannot establish unchanged client identity.
            _, merge = self.propose({**files, client: "-- missing"}, entries)
            git("update-ref", "--no-deref", "HEAD", merge)
            with self.assertRaisesRegex(ValueError, "exercise"):
                ci_scope.scope("push", "0" * 40, merge, None)
            changed = {client: prefix + '#eval r#"a " quote"#\n' + f"#guard (fun (_ : True) => true) {name}\n",
                       test: prefix + f"private lemma use_result : True := {name}\n"}
            tip, _ = self.propose({**files, **changed}, entries)
            self.assertEqual(ci_scope.proposed_changes(self.base, tip).retirements, {})

    def test_missing_registry_and_parent_without_bridge(self):
        files, _ = self.plan(OPENGA)
        head, merge = self.propose(files, None)
        for event in ("pull_request", "push"):
            with self.subTest(event=event), self.assertRaisesRegex(ValueError, "package-retirements"):
                self.scope(head, merge, event)
        head, merge = self.propose(*self.plan(KAWA))
        with self.assertRaisesRegex(ValueError, "QinBridge"):
            ci_scope.proposed_changes(self.base, head, merge=merge)

    def test_incomplete_sources_interface_and_checks(self):
        files, entries = self.plan(BRIDGE)
        entry = entries[BRIDGE]
        invalid = [
            (dict(source=self.history.base), "Historical tree"),
            (dict(files={BRIDGE + "/KawaQin.lean": MODULE}), "source and client"),
            (dict(declarations={}), "historical interface"),
            (dict(tests=[*entry["tests"], "LeanGeometryTests.Missing"]), "Unregistered"),
            (dict(destination="external/openga"), "destination"),
        ]
        for changes, error in invalid:
            with self.subTest(changes=changes):
                head, _ = self.propose(files, {BRIDGE: {**entry, **changes}})
                with self.assertRaisesRegex(ValueError, error):
                    ci_scope.proposed_changes(self.base, head)
        for path in (MAIN, entry["client"], "test/LeanGeometryTests/KawaQin.lean"):
            with self.subTest(missing=path):
                head, _ = self.propose({p: text for p, text in files.items() if p != path}, entries)
                with self.assertRaisesRegex(ValueError, path):
                    ci_scope.proposed_changes(self.base, head)

    def test_compat_needs_config_lock_and_maintained_roots(self):
        files, entries = self.plan(OPENGA)
        for config in ("lakefile.toml", "external/openga/lakefile.toml"):
            with self.subTest(config=config):
                head, _ = self.propose({**files, config: 'srcDir = "Other"\n' + files[config]}, entries)
                with self.assertRaisesRegex(ValueError, "routing"):
                    ci_scope.proposed_changes(self.base, head)
        files, entries = self.plan(QIN)
        for path in ("lakefile.toml", "lake-manifest.json"):
            with self.subTest(unchanged=path):
                head, _ = self.propose({**files, path: self.original[path]}, entries)
                with self.assertRaisesRegex(ValueError, "direct replacement"):
                    ci_scope.proposed_changes(self.base, head)
        lakefile = "external/differential-geometry/lakefile.toml"
        files[lakefile] = files[lakefile].replace(".Live", ".Unrelated")
        head, _ = self.propose(files, entries)
        with self.assertRaisesRegex(ValueError, "maintained module"):
            ci_scope.proposed_changes(self.base, head)

    def test_every_old_and_new_scope_needs_current_evidence(self):
        files, entries = self.plan(OPENGA, QIN, KAWA, BRIDGE)
        head, merge = self.propose(files, entries)
        diff = ci_scope.proposed_changes(self.base, head, merge=merge)
        required = pr_certificate.evidence_scopes(diff)
        reports = reports_for(head, entries)

        def check(records):
            pr_certificate.check_coverage(required, [TARGET], records.values(), head,
                                          retirements=diff.retirements)

        check(reports)
        for package in reports:
            with self.subTest(missing=package), self.assertRaisesRegex(ValueError, package):
                check({p: text for p, text in reports.items() if p != package})
        review = dict(REVIEW, revision=head)
        digest = retirement.digest(entries[QIN])
        original = sha256(log_for(head, QIN, entries[QIN])).hexdigest()
        reused = sha256(log_for(head, "external/differential-geometry", entries[QIN])).hexdigest()
        for invalid in (make_report(review, QIN),
                        reports[QIN].replace(digest, "0" * 64),
                        reports[QIN].replace(original, reused),
                        reports[QIN].replace("+DifferentialGeometry.Live", "+Other.Live")):
            with self.subTest(report=invalid), self.assertRaises(ValueError):
                check({**reports, QIN: invalid})

    def test_existing_successor_still_requires_its_own_report(self):
        files, entries = self.plan(OPENGA)
        # The target landed earlier. The recorded historical compat tree is unchanged.
        existing = {path: text for path, text in files.items() if path.startswith("external/")}
        self.base = self.snapshot({**self.original, **existing}, self.base)
        git("update-ref", "refs/heads/main", self.base)
        head, merge = self.propose(files, entries)
        diff = ci_scope.proposed_changes(self.base, head)
        self.assertEqual(pr_certificate.required_scopes(diff.files), {OPENGA})
        self.assertEqual(pr_certificate.evidence_scopes(diff), {OPENGA, "external/openga"})
        reports = reports_for(head, entries)
        self.history.collect(head, merge, reports=reports.values())
        with self.assertRaisesRegex(ValueError, "external/openga"):
            self.history.collect(head, merge, reports=[reports[OPENGA]])

    def test_local_logs_for_a_paper_and_a_compat_package(self):
        files, entries = self.plan(BRIDGE, OPENGA)
        head, _ = self.propose(files, entries)
        reports, logs = [], []
        for i, (package, text) in enumerate(reports_for(head, entries).items()):
            report = self.history.root / f"{i}.md"
            report.write_text(text)
            reports.append(report)
            if package != "main":
                log = report.with_suffix(".log")
                entry = entries.get(package, entries[OPENGA])
                log.write_bytes(log_for(head, package, entry))
                logs.append(log)
        git("update-ref", "refs/heads/topic", head)
        clone = self.history.root / "local"
        git("clone", "-q", "-b", "topic", str(self.history.repo), str(clone))
        with chdir(clone), redirect_stdout(StringIO()):
            check_contribution.check("origin/main", reports, [TARGET], logs, False)
            # Keep the digest consistent. The audit itself must still be checked.
            original = logs[0].read_bytes()
            bad = original.replace(b"(1 declarations)", b"(0 declarations)")
            logs[0].write_bytes(bad)
            reports[0].write_text(reports[0].read_text().replace(
                sha256(original).hexdigest(), sha256(bad).hexdigest()))
            with self.assertRaisesRegex(ValueError, "replacement audit"):
                check_contribution.check("origin/main", reports, [TARGET], logs, False)

    def test_ordinary_changes_before_and_after_retirement(self):
        files = {**self.original, BRIDGE + "/checks/client.txt": "import KawaQin\n#check Nat\n"}
        head, merge = self.propose(files, None)
        report = make_report(dict(REVIEW, revision=head), BRIDGE)
        self.history.collect(head, merge, checked={BRIDGE}, reports=[report])
        self.assertEqual(self.scope(head, merge, "push"), {BRIDGE})

        files, entries = self.plan(BRIDGE)
        _, self.base = self.propose(files, entries)
        git("update-ref", "refs/heads/main", self.base)
        for path, projects in (("docs/Guide.md", set()), (".github/workflows/lean.yml", {".", KAWA})):
            with self.subTest(path=path):
                head, merge = self.propose({**files, path: "update"}, entries)
                self.assertEqual(self.scope(head, merge, "pull_request"), projects)
                self.assertEqual(self.scope(head, merge, "push"), projects)
                stale = make_report(dict(REVIEW, revision=head), BRIDGE)
                self.assertEqual(self.history.collect(head, merge, checked=projects, reports=[stale]),
                                 ({}, [], []))

        # In a later package change, an already retired package cannot claim a build.
        head, merge = self.propose({**files, KAWA + "/checks/client.txt": "import KAWANegative"}, entries)
        with self.assertRaisesRegex(ValueError, "already retired"):
            self.history.collect(head, merge, checked={KAWA},
                                 reports=[make_report(dict(REVIEW, revision=head), BRIDGE)])
