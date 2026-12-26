# P8.0–P8.5 · Shared foundations and a single library

**Planned.** Begin after the remote [P7-Final](p7-upstreams.md#p7-final)
checkpoint has been verified and [P8-W4](p8-workflow.md) has passed. Start from the revision incorporating
both sets of changes. W0 reads the historical work. W3 can reuse the
acceptance fixes it needs. Keep the architectural changes for this phase.

All six steps are required. If a prerequisite fails, record the precise
gap, remedy and test for resuming. When work starts, point the
[roadmap index](README.md) here and maintain one current handoff. Keep
commits small. At each milestone verify the remote tip and link the
comparison, tests, independent review, rollback commit and remaining
work. Follow the P7 recovery and publication rules under the authorization
for this phase. Apply [formal acceptance](../docs/acceptance.md) to the
actual candidate.

## Historical branches and evidence

| Fixed reference | What to recover |
| --- | --- |
| [Historical main](https://github.com/FilSid/LeanGeometry/tree/6230611fd2cc03ed4a32dbb502b2986fc4a7aa3f) · `6230611fd2cc03ed4a32dbb502b2986fc4a7aa3f` | Reproduce the historical comparison, then check which findings still apply on the current main branch. |
| [refactor/audit-follow-up](https://github.com/FilSid/LeanGeometry/blob/61a81860f80d983dfd59dd83dbf190501ea47804/roadmap/README.md#architecture-follow-up) · `61a81860f80d983dfd59dd83dbf190501ea47804` | Read *Architecture follow-up*, *Gradual Ilmanen migration*, the [historical architecture](https://github.com/FilSid/LeanGeometry/blob/61a81860f80d983dfd59dd83dbf190501ea47804/docs/architecture.md) and the [paper index](https://github.com/FilSid/LeanGeometry/blob/61a81860f80d983dfd59dd83dbf190501ea47804/papers/Ilmanen1995/README.md#shared-foundations). Compare the implementations and tests in the [original diff](https://github.com/FilSid/LeanGeometry/compare/6230611fd2cc03ed4a32dbb502b2986fc4a7aa3f...61a81860f80d983dfd59dd83dbf190501ea47804). |
| [evidence/audit-follow-up](https://github.com/FilSid/LeanGeometry/blob/6a57bcc710c227dcd1a39c48564bc0e8c4f520c4/61a81860f80d983dfd59dd83dbf190501ea47804/README.md) · `6a57bcc710c227dcd1a39c48564bc0e8c4f520c4` | Open the directory named by the full source SHA. Use `migration-review.md`, `abi/`, `intake-review.md`, `tooling-review.md`, `coverage.md`, `checks/`, `trials.md` and `resume/` to trace the migration, acceptance work, maintenance, coverage, trials and recovery. |

Export the pinned evidence into an empty directory and check
`sha256sum -c SHA256SUMS` at its root. The 1,304 entries measure file
integrity. The archive reports local verification with reused artifacts
and incomplete producer diagnostics. Formal acceptance was **NOT READY**.
It provides no count of accepted mathematical claims, hosted CI verdict
or certificate for the new revision. Preserve both branches and the
[P6 evidence](README.md#p6-integration-and-recovery).

## P8.0 · Reconcile the earlier work and extract shared foundations

Compare the pinned revisions, both current branch tips and the new
baseline. For each group of changes record whether it is already present
in equivalent form, reusable directly, needs adapting to new interfaces,
has a better replacement or remains unresolved. Include the reason,
destination commit, tests and rollback point. Recheck only the differences
where the work has already landed. Never overlay the historical branch on
the new baseline. Preserve the P7.0 trusted checker, P7 sources and locks
and W3 workflow fixes.

### Recheck the shared mathematics

The historical comparison starts with 11 source files, 10 destination
modules, 42 public names and 16 comparable definition bodies. Recompute
the scope from the candidate. Follow the
[Ilmanen extraction plan](README.md#gradual-ilmanen-migration) in dependency
order, using the historical subjects below under `LeanGeometry`.

| Subject imports | Scope to preserve |
| --- | --- |
| `Analysis.Calculus.SecondDerivative`, `Geometry.Submanifold.MeanCurvature` | Chart chain rule and the vector mean curvature convention. |
| `Geometry.Submanifold.Variation.Chart`, `MeanCurvatureFlow.ChartArea` | First variation and area evolution for arbitrary velocity, with the flow specializations separately accessible. |
| `GMT.Varifold.Surface`, `GMT.Varifold.SurfaceVariation`, `GMT.Varifold.IntegralSurface` | Surface varifolds with multiplicity, first variation, stationarity and the surface integrality predicate. |
| `GMT.Rectifiable.Surface`, `GMT.Rectifiable.SurfacePatches` | Tangency criteria with their density and cone hypotheses, projection patches and the Lipschitz cover from strong tangents. |
| `MeanCurvatureFlow.Brakke.SquaredCutoff` | The squared cutoff estimate including zeros, with derivative hypotheses retained for applications. |

Compile old paths, new paths and the root in separate processes to expose
missing exports. Check the intended types and `assert_no_sorry` in
registered clients. Compare definition bodies, instance search, transitive
axioms and actual downstream uses, including incidental imports and
private helpers via `import all` such as `inverse_projection_patch` and
`integral_cutoff_divergence_on_open`. Preserve qualified mathematical names
and meaning. Publish a path map and concrete fixes for clients that need
explicit imports. For example, check which clients of
`MeanCurvatureFlow.Basic` need `Geometry.Submanifold.Variation.Chart` for
variation or `MeanCurvatureFlow.ChartArea` for flow corollaries.

Keep smooth MCF and local weak flows accessible separately. Verify that
the smooth foundations no longer import paper-specific Ilmanen proofs.
Test the broad `GMT.Varifold` entry for the existing proper immersion
theorem. Measure and report its remaining transitive dependencies.
Test `GMT.Varifold.Integral`, `GMT.Varifold.IntegralSurface` and
`GMT.Varifold.FirstVariation` independently. Use the
[import and verification checks](../docs/architecture.md#import-checks-and-verification)
before and after extraction.

Revisit all 107 historical targets, the 27 main-library reports and
[Starter](../examples/starter/README.md). A separate count in `coverage.md`
identifies 27 of 103 local targets exercised by behavior tests without a
direct assertion on the exact name. Review each. Add independent named
checks where name stability matters and explain the coverage and limits of
the remaining behavior tests. Size the current review from the actual
declarations and clients.

### Establish the independent package baselines

1. Recompute the import graph and interfaces for `LeanGeometry/Compat/`,
   [Tosatti–KAWA](../papers/Tosatti-KAWA/README.md) and its `QinBridge/`
   child. Build and test the existing packages independently, parent
   first. Inventory `LeanWorkspace.KAWA`, `KAWANegative`, `KawaQin`,
   `KAWATest` and `KawaQinTests`. For every module map its old entry,
   declarations, subject, proof dependencies, destination, tests, source
   passage, contributors and evidence. Derive coverage from that inventory.
2. In isolation, exercise the expanded Qin closure including the Poisson
   interface alongside the main library's Tau Ceti, explicit PaperLib
   imports and existing mathematical objects. Resolve conflicts by group
   with conversions and tests before moving each affected result.
3. Check [review participation](../papers/Tosatti-KAWA/docs/IndependentReview.md)
   along the proof chains through `ComponentPotential` and
   `exists_ddC_of_connected`, and through `VolumeNormalization` and
   `bounded_topPower_iff_bounded_volume`. Preserve earlier disclosures
   including work on `Disconnected`. Find evidence from reviewers
   independent of implementation or arrange the missing reviews before
   P8.4. A review of an endpoint alone leaves its helpers unverified.
4. Check how `scripts/ci_scope.py`, `scripts/pr_certificate.py`,
   `scripts/ci_project.sh` and `.github/workflows/lean.yml` recognize
   parent and child projects. Land and verify any required transition
   rules on the trusted target branch **before** deleting either project.
   Keep the existing checks active during transition. A deletion must
   require the complete migration map and tested main-library replacements.
   A missing directory alone must fail.

## P8.1 · Move mathematical comparisons to Bridges

Move `LeanGeometry/Compat/` to `LeanGeometry/Bridges/` and map public imports
from `LeanGeometry.Compat.*` to `LeanGeometry.Bridges.*`. Group comparisons
by subject, including Grassmannian, Rectifiable, Varifold, Brakke,
Immersion and Kahler. Keep the retired root `compat/` build logic out of
Bridges. For each conversion between representations, normalizations or
models, document hypotheses, direction, scope and conditions for a converse.

Review namespace and declaration names individually. Preserve existing
public uses. Maintain one implementation with forwarding imports or aliases
only where necessary. Record users and removal conditions. New modules
must work independently of the forwards. Publish the path map and update
imports, exports, core instances, tests, the knowledge map, compatibility
notes, source index, scripts and CI paths together. Test root and narrow
imports, explicit PaperLib use and different load orders. Check that the
default dependency set has not expanded.

## P8.2 · Integrate KAWA by mathematical subject

Move the lectures, the negative first Chern class supplement and their
tests in definition and theorem dependency order. Reuse existing definitions
and follow the current [naming rules](../docs/architecture.md#naming).
Record the actual mapping as modules are split.

| Material | Main-library destination |
| --- | --- |
| Complex manifolds and complex differential forms | `LeanGeometry/Geometry/Complex/` |
| Kähler metrics, curvature, potentials and volume | `LeanGeometry/Geometry/Kahler/` |
| Evolution equations and flow results | `LeanGeometry/KahlerRicciFlow/` |

Keep `papers/Tosatti-KAWA/` as the literature index with the lecture source,
statement checklist, errata, counterexamples, proved and open scope,
credits and stable links to the main library. Place reusable mathematics
in the corresponding subject modules. Avoid moving the entire package
under a paper name or into Bridges.

## P8.3 · Split QinBridge and integrate all its results

Classify each `KawaQin` declaration and split mixed modules before moving
them. Put conversions of real and complex operators, gradient, divergence,
integration and volume conventions in Bridges. Place Stokes, Poisson,
potentials, volume, first Chern class, Calabi–Yau, numerical dimension,
noncollapsing and limiting mass in analysis, Kähler geometry or
Kähler–Ricci flow according to subject. Use the same vendored Qin as the
main library. Check for cycles and duplicate definitions.

Keep the strength and counterexamples of the original statements. Test
the following through the new public imports.

- **Lemma 2.1.** Check uniqueness up to constants on each connected
  component, the disconnected counterexamples and the preconnectedness
  condition for a single global constant. Verify the sign and factor of
  two relating the real and complex Laplacians.
- **Proposition 6.4.** Start with a given long-time solution. Check both
  Riemannian volume and the integral of the top power, including their
  factor of `n!`. Choose one positive bound before quantifying over all
  times `t ≥ 0`. Keep the conclusion conditional. Claims of existence
  or a full conjecture would require further proofs.

## P8.4 · Verify replacements and retire both Lake projects

1. Reconcile the module and declaration map row by row. Account for every
   result, counterexample, hypothesis, proof dependency and independent
   client. Run the text clients under `checks/` and `review/`, public
   imports, a standalone main build and downstream tests. Compare types,
   definitions, transitive axioms, declaration inventories and dependency
   edges. Give mathematical reasons and review evidence for any differences
   that cannot be compared literally.
2. Port and exercise the [package verification](../papers/Tosatti-KAWA/docs/Verification.md)
   provided by `scripts/check.py`, `scripts/ReplayImports.lean` and
   `scripts/ExternalReplay/verify.py`. Remove assumptions about working
   directories, old prefixes and fixed module counts. Check originals,
   adaptations and the actual import closure. Preserve project and
   external kernel replay and separate review of timeouts. Distinguish
   direct replay from independent recompilation with declaration and proof
   comparison. Retain all checks and historical evidence at its old SHA.
   Collect fresh evidence for the new revision. Require individual review
   records for the affected auxiliary results before issuing certificates.
3. **Retire QinBridge first, then KAWA.** Proceed only after new entries,
   clients, axiom audits, kernel checks and joint CI pass, all differences
   are explained and historical sources and rollback points are available.
   Remove redundant Lake files, locks, toolchain files, duplicate
   implementations and obsolete build routes. Preserve paper indexes and
   verification material. Repeat the standalone checks from a clean main
   project without the old packages, dependency directories or caches.
   P8.4 stays open if either old project is still needed.

## P8.5 · Verify the integrated library and workflow

- On the final candidate in a clean environment, rerun downstream and
  independent clients, import boundaries, reverse dependencies, kernel
  and transitive axiom checks. Review the knowledge map, paper indexes,
  all three levels of provenance, [architecture](../docs/architecture.md)
  and [contribution guidance](../CONTRIBUTING.md). Recheck F6 after
  renames. Confirm the main library carries both retired projects'
  acceptance duties and historical reports remain readable by revision.
- Repeat the key W1–W4 cases under the new directories and CI routes.
  Use the archived restriction of strong tangents, surface first variation
  comparison and unit tangent recovery as known controls. Record same-host
  replay separately from work by an independent recipient on an unseen task.
- Sample high `maxHeartbeats` settings, slow modules and numbered
  `Closure` files only where integrated into the main library. Split by
  proof dependencies, preserve required results and measure compilation
  cost before and after.
- Reconcile every decision on the historical changes. Regenerate evidence
  for the final SHA. Record rollback commits, any remaining transition
  interfaces and their exit conditions. Update the [P9 starting point](gmt-and-mcf.md).
  Toolchain upgrades, persistent scheduling, remote storage and automation
  platforms remain separate work.

### Publish the combined change

Only after P8.5 passes, follow the [publication decision](p7-upstreams.md#publication-decision).
Refresh the target, verify the complete diff and tested scopes and
repeat local acceptance and independent reviews at the exact final head.
Submit one cumulative PR from `refactor/p7-upstreams` to `main` using
the [template](../.github/PULL_REQUEST_TEMPLATE.md). Cover all stages,
including retired scopes, claims, source records, current certificates,
remaining limitations and ordered rollback points. Observe the
[contribution rules](../CONTRIBUTING.md#before-opening-a-pr) on evidence
and comments. Track hosted CI separately, refresh evidence for any
revision and leave approval and merge to the maintainers. Verify main
after a maintainer merge before relying on newly deployed checks.
