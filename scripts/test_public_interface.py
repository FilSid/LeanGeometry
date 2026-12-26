"""Offline regressions for interface changes, expected claims and evidence."""

import gzip
import json
from pathlib import Path
import tempfile
import unittest

if __package__:
    from . import public_interface as api
else:
    import public_interface as api


ROOT, A, B = 'LeanGeometry', 'LeanGeometry.A', 'LeanGeometry.B'
UP = 'Upstream.Geometry'
BASE, HEAD = 'b' * 40, 'a' * 40
PLAN = dict(base=BASE, candidate=HEAD)
TRUE = ('True', ('propext',))
GRAPH = {ROOT: [A, B], A: [], B: []}


def snapshot(names, graph=GRAPH, revision=HEAD, lock='abc'):
    entries = sorted(m for m in graph if api.acceptance.MODULE.fullmatch(m))
    header = dict(entries=entries, driver='export', lean='compiler', revision=revision,
                  inputs={'lake-manifest.json': lock})
    return header, graph, names


def review(entry, owners):
    metadata = dict(revision=HEAD, module=entry, claim='Fixture claim', source='Test',
                    author='Writer', reviewer='Reader', comparison='Fixture comparison',
                    verdict='pass', declarations=list(owners), providers=owners)
    client = '\n'.join(f'Provider {name} {module}' for name, module in owners.items())
    for name in owners:
        client += f"\ntheorem {name} : True\n'{name}' depends on axioms: [propext]"
    audit = 'Checked 2 declarations (0 private) in 2 modules. Axioms [propext]'
    report = api.acceptance._report(metadata, audit, client)
    return api.pr_certificate.check_coverage(set(), [], [report.strip()], HEAD)[0]


class ComparisonTests(unittest.TestCase):
    def test_two_local_changes_need_both_claims_and_reports(self):
        old = snapshot({}, revision=BASE)
        new = snapshot({'lemmaA': {A: TRUE}, 'lemmaB': {B: TRUE}})
        first, second = review(A, {'lemmaA': A}), review(B, {'lemmaB': B})
        claims = ['lemmaA', 'lemmaB']
        leaves = api.compare(old, new, claims, [first, second])
        self.assertFalse(leaves['complete'])
        for name in claims:
            self.assertEqual(leaves['entry_sets'][leaves['gaps'][name]['uncertified']], [ROOT])
        root = review(ROOT, {'lemmaA': A, 'lemmaB': B})
        result = api.compare(old, new, claims[:1], [first, review(ROOT, {'lemmaA': A})])
        self.assertFalse(result['complete'])
        self.assertEqual(result['unexplained'], ['lemmaB'])
        self.assertEqual(api.compare(old, new, claims, [first])['missing_certificates'], ['lemmaB'])
        extra = api.compare(old, new, claims[:1], [first, second])
        self.assertEqual(extra['unclaimed_certificates'], ['lemmaB'])
        complete = api.compare(old, new, claims, [first, second, root])
        self.assertTrue(complete['complete'])
        self.assertEqual(complete['entry_sets'][complete['certificate_entries']['lemmaA']], [ROOT, A])

    def test_one_upstream_name_through_two_imports(self):
        graph = {A: [UP], B: [UP], UP: []}
        old, new = snapshot({}, graph, BASE), snapshot({'reuse': {UP: TRUE}}, graph)
        claims = [f'{m}::reuse' for m in (A, B)]
        reports = [review(m, {'reuse': UP}) for m in (A, B)]
        result = api.compare(old, new, claims[:1], reports[:1])
        self.assertFalse(result['complete'])
        self.assertEqual(result['entry_sets'][result['gaps']['reuse']['unclaimed']], [B])
        self.assertTrue(api.compare(old, new, claims, reports)['complete'])
        with self.assertRaisesRegex(ValueError, 'local target'):
            api.compare(old, new, ['reuse'])
        with self.assertRaisesRegex(ValueError, 'upstream reuse'):
            api.compare(old, new, [f'{ROOT}::reuse'])

    def test_lock_only_change_can_alter_type_provider_and_axioms(self):
        other = 'Upstream.New'
        old = snapshot({'name': {UP: TRUE}}, {A: [UP], UP: []}, BASE)
        new = snapshot({'name': {other: ('False', ())}}, {A: [other], other: []}, lock='def')
        result = api.compare(old, new)
        self.assertNotEqual(result['inputs_before'], result['inputs_after'])
        self.assertEqual(result['changes']['name']['kinds'], ['axioms', 'provider', 'type'])
        self.assertFalse(result['complete'])
        with self.assertRaisesRegex(ValueError, 'provider differs'):
            api.compare(old, new, reviews=[review(A, {'name': UP})])
        with self.assertRaisesRegex(ValueError, 'axioms differ'):
            api.compare(old, new, reviews=[review(A, {'name': other})])

    def test_hidden_from_leaf_is_a_loss_even_if_still_exported_by_root(self):
        names = {'reuse': {UP: TRUE}}
        old = snapshot(names, {ROOT: [A, B], A: [UP], B: [UP], UP: []}, BASE)
        new = snapshot(names, {ROOT: [A, B], A: [UP], B: [], UP: []})
        result = api.compare(old, new)
        self.assertFalse(result['complete'])
        self.assertEqual(result['entry_sets'][result['gaps']['reuse']['lost']], [B])
        self.assertEqual(result['changes']['reuse']['kinds'], ['visibility'])
        plan = dict(PLAN, groups=[dict(names=['reuse'], reason='Remove the unrelated re-export from B.')])
        self.assertTrue(api.compare(old, new, plan=plan)['complete'])
        with self.assertRaisesRegex(ValueError, 'Stale'):
            api.compare(old, new, plan=dict(plan, base=HEAD))
        with self.assertRaisesRegex(ValueError, 'without a corresponding gap'):
            api.compare(old, snapshot(names, old[1]), plan=plan)

    def test_rename_and_retirement_each_require_explanation(self):
        old = snapshot({'old': {A: TRUE}}, revision=BASE)
        new = snapshot({'new': {A: TRUE}}, {ROOT: [A], A: []})
        self.assertEqual(api.compare(old, new)['unexplained'], ['new', 'old'])
        plan = dict(PLAN, renames={'old': 'new'})
        result = api.compare(old, new, plan=plan)
        self.assertEqual(result['changes']['new']['kinds'], ['renamed'])
        self.assertEqual(result['unexplained'], ['new'])
        self.assertEqual(result['unexplained_retirements'], [B])
        plan.update(groups=[dict(names=['new'], reason='Rename a generated helper.')],
                    retired={B: 'Retire the empty test entry.'})
        self.assertTrue(api.compare(old, new, plan=plan)['complete'])
        self.assertFalse(api.compare(old, new, ['new'], plan=plan)['complete'])
        with self.assertRaisesRegex(ValueError, 'Renames'):
            api.compare(old, new, plan=dict(plan, renames={'old': 'absent'}))

    def test_first_provider_depends_on_public_import_order(self):
        names = {'f.eq_1': {A: TRUE, B: TRUE}}
        old = snapshot(names, revision=BASE)
        new = snapshot(names, {**GRAPH, ROOT: [B, A]})
        result = api.compare(old, new)
        self.assertEqual(result['changes']['f.eq_1']['kinds'], ['provider'])
        self.assertEqual(result['entry_sets'][result['gaps']['f.eq_1']['unclaimed']], [ROOT])

        for entry in (A, B):
            # Neither the former nor the new provider's own entry changed.
            result = api.compare(old, new, ['f.eq_1'], [review(entry, {'f.eq_1': entry})])
            self.assertFalse(result['complete'])
            self.assertEqual(result['entry_sets'][result['gaps']['f.eq_1']['uncertified']], [ROOT])
        with self.assertRaisesRegex(ValueError, 'provider differs'):
            api.compare(old, new, ['f.eq_1'], [review(ROOT, {'f.eq_1': A})])
        self.assertTrue(api.compare(old, new, ['f.eq_1'], [review(ROOT, {'f.eq_1': B})])['complete'])

    def test_local_reexport_requires_evidence_at_the_changed_entry(self):
        names = {'result': {A: TRUE}}
        old = snapshot(names, {A: [], B: []}, BASE)
        new = snapshot(names, {A: [], B: [A]})
        unchanged = review(A, {'result': A})
        result = api.compare(old, new, ['result'], [unchanged])
        self.assertFalse(result['complete'])
        self.assertEqual(result['entry_sets'][result['gaps']['result']['uncertified']], [B])
        self.assertTrue(api.compare(old, new, ['result'], [review(B, {'result': A})])['complete'])
        plan = dict(PLAN, groups=[dict(names=['result'], reason='B now re-exports A by design.')])
        self.assertTrue(api.compare(old, new, ['result'], [unchanged], plan)['complete'])
        self.assertFalse(api.compare(old, new, ['result'], plan=plan)['complete'])
        lost = api.compare(snapshot(names, new[1], BASE), snapshot(names, old[1]), ['result'], [unchanged])
        self.assertFalse(lost['complete'])
        self.assertEqual(lost['entry_sets'][lost['gaps']['result']['lost']], [B])

    def test_unchanged_upstream_claim_retains_its_entry(self):
        names = {'reuse': {UP: TRUE}}
        old = snapshot(names, {A: [UP], B: [], UP: []}, BASE)
        new = snapshot(names, {A: [UP], B: [UP], UP: []})
        result = api.compare(old, new, [A + '::reuse'], [review(A, {'reuse': UP})])
        self.assertFalse(result['complete'])
        self.assertEqual(result['claims_without_interface_changes'], [A + '::reuse'])
        self.assertEqual(result['entry_sets'][result['gaps']['reuse']['unclaimed']], [B])


class StorageTests(unittest.TestCase):
    def load(self, rows):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'snapshot.gz'
            with gzip.open(path, 'wt') as stream:
                for row in rows:
                    print(json.dumps(row), file=stream)
            return api.read_snapshot(path)

    def test_complete_export_and_structural_types(self):
        header = snapshot({})[0]
        table = [['const', 'Nat', []], ['app', 0, 0]]
        row = [A, [], table, [['f', 'def', [], 1, []]]]
        rows = [header, [ROOT, [A, B], [], []], row, [B, [], [], []], dict(modules=3, declarations=1)]
        snap = self.load(rows)
        self.assertTrue(api.compare(snap, snap)['complete'])
        shifted = [['nat', 2], table[0], ['app', 1, 1]]
        self.assertEqual(api.types(table)[1], api.types(shifted)[2])
        self.assertNotEqual(api.types(table)[1], api.types([table[0], ['lam', 0, 0, 'x', 0]])[1])
        for broken in (rows[:-1], [*rows, row], [*rows[:-1], row, rows[-1]],
                       [header, [ROOT, [A, B, UP], [], []], *rows[2:]],
                       [dict(header, entries=[A, ROOT]), *rows[1:]]):
            with self.subTest(broken=broken), self.assertRaises(ValueError):
                self.load(broken)


if __name__ == '__main__':
    unittest.main()
