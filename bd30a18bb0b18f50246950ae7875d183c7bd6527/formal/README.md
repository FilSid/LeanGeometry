# Final local acceptance of LeanGeometry at bd30a18

[Source](https://github.com/FilSid/LeanGeometry/tree/bd30a18bb0b18f50246950ae7875d183c7bd6527) · [Base](https://github.com/FilSid/LeanGeometry/tree/2b22c85444be823e052204b37bd1d9298de13c69) · [Complete scope](audit/scope.md) · [Build inputs](provenance.md) · [First deployment review](audit/rollout.md)

This is the formal local record for one exact source revision. The [earlier preflight](../README.md) stays intact. The PR, hosted checks and maintainer decision are separate.

## Review and delivery

The comparison covers [287 paths](logs/paths), 132 commits and [107 named claims](claims66.txt). An independent reviewer reconstructed the changes before checking the [public import table](../scope66.tsv). Its client paths are relative to the root of this evidence branch. The [plan](logs/plan) requires main and Starter records. KAWA and QinBridge changed documentation and verification tooling with unchanged mathematical inputs. Both ran in full.

- [Integral varifolds and Brakke flow](reviews/integral.md) covers 30 targets.
- [Tangents, first variation and density](reviews/tangent.md) covers 44, including unit tangent transfer. See the [root call and failure without inclusion](logs/transfer).
- [Model comparisons, imports and Starter](reviews/models.md) covers 33 targets and the weighted Gaussian application. The upstream uses are Mathlib's restriction and tangent norm results and Tau Ceti's trivial connection and its evaluation. The regularity instance belongs to LeanGeometry.
- [Independent records](reviews) and [27 newly issued certificates](certificates) share the numeric group IDs in the table. The exact import and declaration determine the scope of each record. The [Starter report](starter/starter-report.md) has its own [combined log](starter/starter.log). Its two Lake notices concern absent nested manifests for the in-tree path dependencies. All inherited pins and the original root lock were verified.

The local reviewers were separate AI sessions with no role in the changes under review. They compared the candidate with the source passages, clients, prior objections and resolutions. These are unsigned independent judgments within the documented scope. In particular, neither almost-everywhere existence of unit tangents nor the full smooth-to-Brakke comparison is claimed.

## Execution

| Verification | Observed result |
| --- | --- |
| [Strict root build](logs/root) | 1,538 library modules and 127 registered test modules. Both compatibility packages compiled from their generated sources. |
| [Independent checks and applications](logs/clients) | All 23,919 library declarations including 14,960 private ones. Only `propext`, `Classical.choice` and `Quot.sound`. Ilmanen 14,451 declarations, Q-valued 8,533. DLS callers and dependencies, PaperLib, all 16 topic imports, all four additional Gaussian clients, 27 archived application clients, a general Borel client and six documentation examples passed. |
| [Starter](starter) | Fresh downstream build, independent applications, exact example, Mathlib-only entry and axiom checks. [Additional public application](logs/starter-extra) covers zero dimension and translated kernels. |
| [Independent papers](logs/papers) | KAWA 186 modules, 2,628 declarations, 12,164 edges and 163 clients. QinBridge 35 modules, 432 declarations, 3,102 edges and 33 clients. All four generated tables match. |
| [Repository](logs/workflow) and [additional agent suites](logs/agents) | 13 skills, import boundaries, names, registration, 87 workflow tests, 39 shared checker tests and 268 other tests including draft preservation. See also the exact-head [links](../checks/links.log) and [math rendering](../checks/math.log) checks. |
| [Batch log](logs/issuance) and [independent checks](logs/covered) | Strict build, registered tests, full audit, one fresh Lean process per import. Exact historical provider, type and axiom output compared after issuing new records. |
| [Offline replay](logs/replay) and [negative controls](logs/negative) | All reports, all names and the raw log checked together. The independent match also enforces exactly one occurrence per target. |

## Replay

Obtain the source and evidence histories separately. Verify `SHA256SUMS` from the evidence root, then work from a trusted clean checkout of the source revision above. Follow [the acceptance instructions](https://github.com/FilSid/LeanGeometry/blob/bd30a18bb0b18f50246950ae7875d183c7bd6527/docs/acceptance.md) and check the locks and provenance. Prepare the dependencies and build with `lake build --wfail LeanGeometry LeanGeometryTests`. Set `D` to this directory in the evidence checkout. The archived application clients are available at the paths in the table. For the package stdin files set `A="$D/starter"`.

```bash
bash "$D/replay.sh"
```

This invokes the frozen contribution checker with the actual base, all 107 expectations, both kinds of reports and the original package log. It regenerates the probes from the reviewed identifiers and compares live Lean output. Read the mathematical reviews, source and log independently. The collector does not replay Lean or authenticate reviewers.

The collector checks coverage as a set. Repeating the same `Claim:` line does not certify a different declaration, and the collector alone does not reject this redundancy. The exact-list comparison for this submission checks both cardinality and multiplicity independently. A wrong reuse path, missing report, stale record, absent log or unrelated log fails its corresponding check.
