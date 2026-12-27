# Comparing public interfaces

For ordinary work check the [public contract](architecture.md#downstream-compatibility)
using real downstream applications. This full comparison is a migration
tool. Use it for [P7](../roadmap/p7-upstreams.md#p71a-comparison-baseline)
and other broad changes such as dependency replacements, including those
made only through the lockfile. Treat generated helpers, internal
dependencies and compiler output as evidence at the measured revision. Keep the independent
[acceptance review](acceptance.md), package checks, ordinary CI and PR
evidence. A clean comparison establishes the coverage of the supplied
inventories only.

## Capture both revisions

Use two clean, trusted worktrees at the exact base and candidate commits.
Build each against its own pinned inputs and check compiler identity and
build freshness. A clean Git status alone cannot detect stale or substituted
build products. Keep a single reviewed copy of the comparison scripts for
both runs. Never run a candidate's build or importer in the trusted PR
certificate collector.

From the checkout containing the reviewed scripts, set `base` and `candidate`
to the absolute paths of the two worktrees. Keep outputs outside both.

```sh
tool="$PWD/scripts/public_interface.py"
out=$(mktemp -d)
(cd "$base" && lake build --wfail && python3 -B "$tool" export "$out/base.gz")
(cd "$candidate" && lake build --wfail && python3 -B "$tool" export "$out/candidate.gz")
python3 -B "$tool" compare "$out/base.gz" "$out/candidate.gz" > "$out/diff.json"
```

The exporter compiles [a native Lean driver](../scripts/PublicInterface.lean)
in a temporary directory and uses `lake --no-build env`. It imports
`LeanGeometry` and every library module at the public export level. Each
module contributes its ordered public imports, public constants, defining
module, structural types and transitive axioms. Private names are omitted.
The importer uses the pinned compiler's axiom data for imported declarations
and checks every lookup. Some generated declarations occur in multiple
modules. For each entry the comparator follows public edges only and takes
the first provider in Lean's dependency-first import order.

Snapshots are gzip-compressed JSON Lines. The header records Git revision,
compiler revision, driver digest, root input digests and entry list.
Each module row contains the module, public imports, a table of shared
type expressions and declaration records. Each declaration records name,
exported constant kind, universe parameters, type table index and axiom
names. The constant kind reflects the public environment, which can hide
a theorem's proof behind an axiom declaration. The final totals count
modules and declaration records across providers. Verify artifact provenance
when sharing snapshots. The comparator checks totals, imports, compiler and
driver compatibility but cannot authenticate files supplied by others.

## Reconcile results and evidence

The first comparison intentionally supplies no claims or certificates.
On a coverage gap it writes the diff and exits with status 1. A malformed
snapshot, stale decision or contradictory certificate instead stops the
check with a diagnostic. Inspect `changes` by public name. Each side lists
providers, entry sets, type digests and axiom lists. Resolve each `entries`,
`unclaimed`, `uncertified` or `lost` ID through `entry_sets`. A type digest
covers the exported kind, universe parameters and expression tree,
including binder names and annotations, independent of table indices
and expression metadata.

Derive the expected deliveries independently from the request, source and
review. Compare all three inventories by supplying repeated `--expect`
and `--report` arguments. Use a plain name for a local result and the
exact `IMPORT::NAME` for each upstream reuse. Supply one current main-library
certificate per report file. For example, after setting the three paths
to the reviewed artifacts, rerun the comparison.

```sh
python3 -B "$tool" compare "$out/base.gz" "$out/candidate.gz" \
  --expect Local.result --expect LeanGeometry.A::Upstream.result \
  --report "$local_report" --report "$reuse_report" \
  --decisions "$decisions" > "$out/reconciled.json"
```

The checker parses certificates for the candidate revision and compares
the entry, provider and transitive axioms against the snapshot. Review
`missing_certificates`, `unclaimed_certificates` and all `gaps`. Resolve
`certificate_entries` through `entry_sets` to see which imports each
certificate key actually tested.

Each changed entry needs evidence or an explicit explanation. A local
name covers the claim across local exports, but a certificate only
checks the entry that its client imports. If a leaf gains a result and
the root re-exports it, test both entries or document the re-export.
A provider change at the root requires attention even if both leaf
modules still expose the same name. The diff distinguishes changes
outside the expected claims (`unclaimed`) from claimed changes lacking
a matching client (`uncertified`). Neither can explain a visibility loss.

Use `scripts/check_contribution.py --base REF --replay` with the same claims
and reports, plus required package evidence and logs, to verify the
actual Lean client output including printed signatures. Inspect
`claims_without_interface_changes` too. This list retains each claim key
and checks the reported entries, or the claim scope if no report exists.
Review important definition bodies, instances and behavior at the
intended type, even if types and axioms match. Check affected callers and
independent clients. An unchanged signature can conceal a change of
mathematical meaning.

## Explain remaining differences

Omit `--decisions` when no exceptions are needed. Otherwise prepare a JSON
record for these exact revisions, with one reason per group of named
helpers or migration changes. In this example the reviewer documents
a renamed helper and a retired import. Replace the sample values with
the actual revisions and findings.

```json
{
  "base": "FULL_BASE_SHA",
  "candidate": "FULL_CANDIDATE_SHA",
  "renames": {"Old.helper": "New.helper"},
  "groups": [
    {"names": ["New.helper"], "reason": "The generated helper followed the parent rename. The public caller still passes its original client."}
  ],
  "retired": {"LeanGeometry.Old": "Its consumers now use LeanGeometry.New."}
}
```

List renamed results under their new names. Rename pairs must connect
distinct removals to distinct additions. Explain each lost visibility,
rename, unclaimed or uncertified change. Include all affected entries
for grouped changes. Account for retired modules, even empty ones.
A decision leaves the gap visible in the report and cannot supply a
missing certificate or reconcile an extra one. Reject any unexplained
loss or rationale that fails independent review. Record the reviewed
diff and the evidence for the exact revisions alongside the migration.
