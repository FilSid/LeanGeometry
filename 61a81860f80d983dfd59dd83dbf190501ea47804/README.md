# Audit follow-up at 61a8186

Source `61a81860f80d983dfd59dd83dbf190501ea47804` on
`refactor/audit-follow-up`, tree `8dc8cd337fdaa48ead1c8fad9c244c74bd2c5904`,
base `6230611fd2cc03ed4a32dbb502b2986fc4a7aa3f`.
The evidence branch is separate. All records here are unsigned.

**Local verification only. Formal acceptance is NOT READY.** The published
[LG4 image](../6230611fd2cc03ed4a32dbb502b2986fc4a7aa3f/README.md) supplied
the existing dependencies and build artifacts. Matching pins and strict
local checks cannot recover missing producer diagnostics. No new
certificate, hosted CI, publication or merge is claimed. A formal delivery
would require the build evidence, independent acceptance review and
certificates at the candidate revision. The new issuer rejects missing or
mismatched build decisions. Its log binds the supplied file by SHA-256.
The lead and maintainer must still inspect the linked jobs and logs.

## Changes and independent review

- [Mathematical migration](migration-review.md) covers statements, constants
  and proof changes during development. All 42 relocated public names can
  be imported from their original files and their ten destination modules.
  The new [isolated checks](abi/probes.log) address the possible masking
  noted in review. [Permanent clients](coverage.md) distinguish the 27
  historical definitions and structures without individual assertions.
- [Intake review](intake-review.md) covers a development diff. Subsequently
  the issuer disabled automatic cache downloads, documented private cache
  use through issuance and gained a test of those settings. The issuer
  requires one reviewed provenance record per shared run. Historical
  reports remain readable. CI still relies on review to detect omissions.
- [Maintenance review](tooling-review.md) compares actual uses with historical
  changes. We removed the one-time CI bootstrap, consolidated duplicated
  mathematics and replaced duplicated timing tables with references.
  No new service, workflow or required second account was introduced.
- [Recovery and research trials](trials.md) include checked Lean sources,
  two new research tasks and an independent continuation of the archived
  unit tangent estimate. The setup used one host. A cross-machine trial,
  general speedup and protected long-term archive remain open.

## Local checks on 2026-12-26

The full build began during the migration. The strict build and tests were
repeated on the final sources. The [last local run](checks/verification.log)
prints the staged tree that became the source commit. Build and test
artifacts were reused across runs. The library reported 23,917 declarations
including 14,958 private ones, in 1,547 modules. The 8,959 nonprivate
declarations match the previous **count**. The full audit and the Ilmanen
and Q-valued audits report only `propext`, `Classical.choice` and
`Quot.sound`. The Ilmanen audit now counts fewer declarations under that
module prefix because implementations moved into their subjects.

| Scope | Evidence |
| --- | --- |
| Repository | [Verification](checks/verification.log) covers 18 locked packages, 13 skills, 1,547 library modules, 133 test modules, 92 workflow tests, six pure pipeline tests, shell syntax, workflow parsing, separate strict build and test. |
| Root | [Joint build](checks/full.log) and [local CI](checks/ci-root.log) including 16,812 Lake jobs, three transitive audits, DLS, PaperLib, both Starter entries and 20 isolated knowledge-map entries. [Four additional Gaussian checks](checks/gaussian.log) ran separately. |
| Historical targets | [Replay](checks/recheck.log) verified the original formal scope, 27 reports and Starter. For all 107 main targets the new public clients reproduced the defining modules, printed signatures and axiom lists exactly. Only validated identifiers were used to regenerate clients. |
| KAWA | [Local CI](checks/kawa.log) checked 186 modules, 2,628 declarations, 12,164 edges and 163 test files. Both generated tables matched. |
| QinBridge | [Local CI](checks/bridge.log) checked 35 modules, 432 declarations, 3,102 edges and 33 test files after building 1,383 upstream DifferentialGeometry modules. Both generated tables matched. |

The two paper projects used their own manifests. Identical pinned Git
packages were shared through local symlinks. QinBridge used its own
DifferentialGeometry checkout at `260d78bde1734eea2c25ed8b015c254d680f481f`.
The [initial two-thread run](checks/bridge-initial.log) was deliberately
interrupted to use the available four cores. The final run reused the
completed outputs and ran the full command. All three projects found
the Mathlib archives already present. No lock was changed.

## Reproduction

Use a verified evidence export and a source checkout at the exact commit.
Let `e` point to this absolute evidence directory. Prepare each checkout
using the matching project locks, including PaperLib. Run from the root.
The paper checks must run in the order shown.

```bash
set -euo pipefail
test "$(git rev-parse HEAD^{tree})" = 8dc8cd337fdaa48ead1c8fad9c244c74bd2c5904
python3 scripts/check_dependency_lock.py
python3 .agents/scripts/verify_repository.py
python3 scripts/check_imports.py
python3 -B -m unittest discover -s scripts -p 'test_*.py'
python3 -B -m unittest discover -s .agents/skills/lean-orchestrator/tests/pipeline -p test_lean_check.py -k PureTests
bash -n scripts/ci_project.sh
lake build --wfail
lake test --wfail
bash scripts/ci_project.sh .
for name in GaussianAxioms InitialGaussianAxioms GaussianDensityPublic InitialGaussianPublic; do
  lake env lean -j1 -DwarningAsError=true "test/independent/$name.lean"
done
PYTHONPATH=. lake env python3 -B "$e/checks/recheck.py" "$e/.."
lake env python3 "$e/abi/probes.py"
LEAN_NUM_THREADS=2 bash scripts/ci_project.sh papers/Tosatti-KAWA
LEAN_NUM_THREADS=4 bash scripts/ci_project.sh papers/Tosatti-KAWA/QinBridge
```

## Comparing the imports and declarations

[Before](checks/closure-before.log) and [after](checks/closure-after.log)
use local transitive module counts including the entry itself and private
imports. Run `PYTHONPATH=. python3 "$e/checks/closure.py"` at each revision.
The smooth MCF topic loses its last three paper dependencies and its
basic entry falls from six local modules to two. The broad varifold
topic rises from 63 to 75, retaining 53 Ilmanen modules for the existing
immersion theorem. General users can import `GMT.Varifold.Integral` and
`GMT.Varifold.FirstVariation` alone. The count outside the root import
falls from 28 to 18. PaperLib stays opt-in.

[Fingerprints](abi/validated.tsv) compare 42 moved public declarations,
12 moved private declarations, three private duplicates and 22 further
declarations. The extracts omit theorem proofs. For the 42, all types and
16 non-proof bodies match after matching universe parameters by position,
normalizing generated binder suffixes and accounting for private module
paths. This comparison does not guarantee all collateral imports. See
the review and the source's `docs/architecture.md` before relying on one.

The raw extracts are compressed. To check the comparison, use the new
checkout and a fresh temporary directory.

```bash
set -euo pipefail
work=$(mktemp -d)
cp "$e/abi/"{check.py,old.mods,new.mods,old.lean,new.lean} "$work/"
for tag in old new; do gzip -dc "$e/abi/$tag.jsonl.gz" > "$work/$tag.jsonl"; done
python3 -B "$work/check.py"
cmp "$work/validated.tsv" "$e/abi/validated.tsv"
```

To regenerate the extracts, run the following at `6230611` for `tag=old`
and `61a8186` for `tag=new` after building each revision. Rerun the
comparison from the new source. The old input came from the original
LG4 build at the base. The new input used the rebuilt modules. The two
Lean exporters specialize the project's Ilmanen exporter to the module lists.

```bash
ILMANEN_DUMP="$work/$tag.jsonl" lake env lean -j1 -DwarningAsError=true "$work/$tag.lean"
```
