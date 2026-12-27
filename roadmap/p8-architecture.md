# P8.0–P8.5 · Shared foundations and a single library

## Current task

**2026-12-27 UTC · P8.4 verification and P8.5 development.** W0 through W4, P8.0
through P8.3, [joint verification](p8-results.md#complete-joint-readback)
at `155b3a78` and [QinBridge retirement](p8-results.md#qinbridge-retirement)
at `58ab037c` passed. KAWA retired at `39205257` after the child
packet passed. [Parent verification](p8-results.md#kawa-retirement-and-clean-build-inputs)
is in progress on the exact retirement revision. Roadmap pushes leave that
checkout unchanged. Preserve both historical scopes,
the P7 entries, the [21 source reviews](p8-results.md#p83-independent-source-decisions)
and the checked child archive. Roll back KAWA to `9b974387`.

The [first standalone attempt](p8-results.md#standalone-build-recovery)
ran out of disk. Keep its failure log separate. The second
invocation at `39205257` passed empty-input verification and started
from scratch. Prefer [hosted cold verification](p8-results.md#hosted-cold-verification)
on the exact revision. Check run 52079336724, download and inspect
the artifact, and keep its producer separate from the in-flight
local build for incremental work. The first [P8.5 reader comparison](p8-results.md#review-and-check-costs)
and [independent review](p8-results.md#independent-findings-on-the-first-revision)
have a [follow-up and scope check](p8-results.md#second-review-and-cumulative-preflight).
Verify the worker and [new handoff](p8-results.md#new-handoff) with
integrated products. The [timing series](p8-results.md#supplying-the-outgoing-parameter)
ended at run 52087929855. Freeze both proof edits for exact type,
caller, axiom and independent review with the cumulative change.
Use a separate read-only hosted workflow for the final cold build.
Keep the exercise
off the public branch. Require both project and Qin kernel replays, fallback
review, downstream applications, individual helper and provider
review, all successor commands, actual tests, fresh reports and
the cumulative physical comparison before declaring P8.4 complete.
Reissue all affected records on further changes. The maintainer
updated the [remaining plan](#keep-research-work-small) during the
cold build. Complete P8.4 as agreed. In parallel simplify routine acceptance,
public API protection, CI and agent guidance in P8.5. Check both
ordinary and migration outcomes before publishing. The existing
trusted base must enforce all current migration obligations. PR
count is flexible. Keep the future policy separately reviewable.
P8.5 closes focused development. Preserve [open mathematics](gmt-and-mcf.md#open-research-directions).
No direct main push, force push or merge by agents.

- **Baseline and rollback.** [P7-Final](p7-upstreams.md#p7-final) is
  `5ef2f37e9f3cdfe76b5ac2f723e99c003f747487` on `refactor/p7-upstreams`.
  Trusted main at planning was `a6d0c3930d7b0a6a75501775e6d28d19f2d80874`.
  Keep [P7 evidence](../docs/p7-verification.md#p7-final-evidence-boundary)
  at its own SHA. No P7 certificate transfers to a new head.
- **On resumption** follow the [recovery steps](p7-upstreams.md#publishing-and-resuming).
  Verify both remote tips, local changes, active checks and evidence.
  Keep the unchanged P7 control separate from the working branch.
- **During P8** after each context compaction fetch the integration branch,
  follow its remote [current work link](README.md) and read the complete
  current task from that remote revision. While this page is active use
  `git show origin/refactor/p7-upstreams:roadmap/p8-architecture.md`.
  Reconcile with the checkout, running work and evidence. Ordinary
  contributors keep the [short handoff](agent-workflow.md#p26-leave-a-short-usable-handoff).

## Integration rules

Follow the [historical dispositions](p8-workflow.md#historical-dispositions)
and [independent source review](p8-workflow.md#independent-source-review)
for key mathematical work, including changes to old definitions and callers.
All six steps are required. If a prerequisite fails, record the precise
gap, remedy and test for resuming. Proceed with unaffected work.
Keep one current task on this page. Keep commits small. Push at each milestone, verify the remote tip and link the
comparison, tests, independent review, rollback commit and remaining
work. Follow the P7 recovery and publication rules under the authorization
for this phase. Apply [formal acceptance](../docs/acceptance.md) to the
actual candidate. Repeat [cumulative preflight](../docs/package-retirement.md#repeatable-cumulative-preflight)
after major structural changes, before, between and after retirements
and at final delivery. Use the current trusted base and independently
reviewed readers with full history. Verify both the PR diff and the
ordered local merge. Label scope-only checks and simulated evidence.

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
where the work has already landed. The historical source changed 74
paths. At P7-Final, 19 of those paths
also changed on the integration branch. An isolated merge comparison
reported seven text conflicts. Recompute after W4 and check semantic
conflicts even in clean merges. Never overlay the historical branch on
the new baseline. Preserve the P7.0 and P7.0b trust boundaries, P7
sources and pins, and W3 workflow fixes.

### Recheck the shared mathematics

The historical comparison starts with 11 source files, 10 destination
modules, 42 public names and 16 comparable definition bodies. The 79
archived comparisons include those 42 names, 12 private relocations,
three private deduplications and 22 direct comparisons. Replaying the
old exports reproduced the table, which excludes theorem proof bodies.
Recompute the scope from the candidate. Follow the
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
the remaining behavior tests. Revisit the positive-dimensional atom
and Brakke endpoint clients. Recheck live sample locations and actual
Lean references with each driver edit. Size the current review from the
actual declarations and clients.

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
   parent and child projects. Recheck the deployed P7.0b transitions
   on trusted main **before** deleting either project. If a necessary
   rule is missing, keep the projects until maintainers deploy it.
   This plan grants no additional PR. Keep existing checks active.
   Require the complete migration map and tested replacements for deletion.
   A missing directory alone must fail.

Apply the [retirement policy](../docs/package-retirement.md) to the
inventory early. At P7-Final the parent and child axiom tables contain
1,516 and 212 public rows with 1,716 distinct names in total. They have
165 and 35 direct text clients. Recount from the trusted trees. Preserve
the package and every public `module::declaration` before reconciling
duplicate names. Map every source and each text client, with a distinct
registered exercise per text client and a separate independent client
per owner. Preserve the probes and audit every replacement module.

Generate the inventory once and maintain it as modules split. Keep it
separate from `docs/package-retirements.json` while the projects are
active. Keep both projects independently buildable throughout P8.1–P8.3.
Preserve the matching ancestral package trees, ownership and audit
tables required by the trusted predecessor.

## P8.1 · Move mathematical comparisons to Bridges

Classify the declarations in all of `LeanGeometry/Compat/` by use.
P7-Final has 19 modules, including six PDE modules. Move comparisons
to `LeanGeometry/Bridges/` and map their public imports to
`LeanGeometry.Bridges.*`. Place independent definitions and results in
their mathematical subjects. Split mixed modules as needed. Test
`(1,1)` in two PDE coordinates. The product norm is 1 and the explicit
Euclidean length is √2. Retest the two elliptic endpoints and heat
kernel scaling. Group comparisons by subject, including Grassmannian,
Rectifiable, Varifold, Brakke,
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
Update the P8.0 map as modules split. Test each group from its public
entry. Track the lecture's argument, actual
Lean dependencies and requested coverage separately. An alternative
proof can settle a theorem while a requested supporting result stays open.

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
Apply W2 to public clients with the original inputs. Resolve proof-chain
review gaps as helpers move. Preserve the independence disclosures.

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
3. On a frozen revision with both projects present, run the
   [W3 hosted rehearsal](p8-workflow.md#joint-ci-for-p84) for the root,
   parent, child, replacements, clients, audits and kernel checks.
   Build KAWA before QinBridge under their respective locks. Explicitly
   exercise proposed replacements from the inventory while both old
   projects are active. The deployed selector cannot infer these future
   retirements. Verify actual hosted logs against the exact inputs. Reassess
   later changes and rerun affected checks. In isolation rehearse the child
   transition and joint deletion against the deployed policy. Preserve
   original trees and audit tables at the source required by that policy.
4. **Retire QinBridge first, then KAWA.** Proceed only after new entries,
   clients, axiom audits, kernel checks and joint CI pass, all differences
   are explained and historical sources and rollback points are available.
   For each project, commit removal and its retirement entry atomically.
   Verify the child transition before removing its parent.
   Preserve the P7 entries. Move needed checks, tools and clients out
   of the retiring paths. Remove obsolete Lake files, locks, toolchains,
   duplicate implementations and build routes. Keep paper indexes,
   historical evidence and links to the relocated checks.
5. Verify the intermediate child retirement and cumulative deletion.
   Reject parent-first removal and omissions. For each retired owner
   verify the entry digest, replacement build, tests, independent client,
   recursive audit, complete log and current report. Require named main
   certificates for all mapped targets with the correct providers.
   Never certify a build of an absent package. Recheck the standalone
   library in a clean environment without old packages, dependency
   directories or caches. P8.4 stays open if either old project is needed.

## P8.5 · Verify the integrated library and workflow

### Keep research work small

**Decision of 2026-12-27.** P8.5 ends this development effort.
LeanGeometry serves research across geometry. Prefer changes that make
a concrete theorem easier to find, use, prove or check. Measure the
cost of the ordinary contribution path and the value of each safeguard.
Keep the [open mathematical questions](gmt-and-mcf.md#open-research-directions)
available without scheduling another development phase.

1. **Keep this migration fully accountable.** Close P8.4 at its actual
   retirement revision before final acceptance. Parallel P8.5 development
   and temporary hosted verification are authorized. Preserve the two original projects by
   revision, the exact four replacement mappings, every physical
   provider and all dated evidence. Repeat the full migration procedure
   for the final head. Compare both versions of the checker on the real
   cumulative change. Include a failing case for each missing obligation.
2. **Simplify routine mathematics.** From AGENTS.md or CONTRIBUTING.md
   lead directly to the statement, its source, a real application and
   the checks that matter. Require an independent mathematical review.
   For key work, obtain a fresh source expectation before exposure to
   the implementation. Keep a short trace of who reviewed which
   revision, the source, how the result is used, the judgment and any
   limits in the existing review or index. Revisit affected mathematics
   when it changes. Remove mandatory certificate generation, claim
   formatting, comment collection and replay for ordinary changes.
   Keep strict compilation, registered tests, independent callers,
   transitive axiom safety, source and license checks.
3. **Use the existing trusted check.** Classify the actual Git changes
   at the base. A body label, file count or candidate script cannot
   waive work. Preserve identity, open PR and target checks, complete
   history, fork and ordered test merge checks, build coverage and the
   required job. Check mixed changes under their full obligations.
   Keep a short automatic CI record separate from mathematical judgment.
   Test ordinary contributions under the proposed policy directly
   while the deployed checker still governs this migration.
4. **Separate public contracts from migration evidence.** Preserve
   documented imports, mathematical signatures, hypotheses, instances
   and compatibility needed by real callers. Exercise them through
   downstream uses. Keep compiler-generated helpers, private dependency
   graphs, full historical inventories and exact counts as evidence for
   the corresponding revision. Avoid permanently pinning incidental
   implementation details. Keep checking current private declarations
   for unsafe axioms. Avoid repeating one-time comparisons and duplicate
   builds in routine CI. Retain the full checks for actual transitions
   and the historical trail. Document when temporary interfaces can go.
5. **Prove the cost and safety changes.** Compare a small mathematical PR
   before and after, including required actions, builds and wall time.
   Exercise missing review or source fidelity, unusable callers, changed
   providers, unsafe axioms, stale revisions, registration and retirement.
   Distinguish CI rejections from independent mathematical findings.
   Repeat the unseen cross-model handoff since delivery changes. Do not
   create another framework or a parallel set of instructions.

### Final verification


- Sample high `maxHeartbeats` settings, slow modules and numbered
  `Closure` files only where integrated into the main library. Split
  measured bottlenecks by proof dependency, preserve required results
  and compare compilation costs before and after.
- Reconcile the historical dispositions. Record rollback commits,
  remaining transition interfaces and their exit conditions. Update
  the [research outlook](gmt-and-mcf.md#open-research-directions). Toolchain
  upgrades, persistent scheduling, remote storage and automation platforms
  remain separate work.
- Verify that both temporary workflows remain absent from the final head.
  Keep its run references. Regenerate evidence for the final SHA.
  Repeat cumulative preflight with the current
  trusted base and the candidate separately. Check that compact claims
  reproduce the reviewed target inventory and every required provider.
- On the final candidate in a clean environment, prefer hosted runners
  for large cold builds. Use a verified incremental chain for local
  evidence on unchanged pins. Rerun downstream and
  independent clients, import boundaries, reverse dependencies, kernel
  and transitive axiom checks. Review the knowledge map, paper indexes,
  all three levels of provenance, [architecture](../docs/architecture.md)
  and [contribution guidance](../CONTRIBUTING.md). Recheck F6 after
  renames and confirm that DLSMain and DLSIntrinsic ran. Verify that the
  main library carries both retired projects' acceptance duties and
  historical reports remain readable by revision.
- Repeat the key W1–W4 cases under the new directories and CI routes.
  Use the archived restriction of strong tangents, surface first variation
  comparison and unit tangent recovery as known controls. Record same-host
  replay separately from work by an independent recipient on an unseen task.
  Run the new transfer on fresh mathematics under the revised delivery
  path. Reopen affected checks and
  reissue evidence after any further edit.

### Publish the combined change

The [publication decision](p7-upstreams.md#publication-decision) leaves
the number and ordering of PRs open. Keep the migration and the future
routine policy in separately reviewable and reversible commits. Plan
to submit the verified cumulative branch to main together so the
existing trusted checker evaluates all migration duties before the
lighter policy can take effect. Provide a focused comparison for the
policy change. Split out a follow-up if review or a trust dependency
requires it. Never depend on an unmerged policy to accept its own PR.

Refresh the target, verify the complete diff and tested scopes and
repeat local acceptance and independent reviews at the exact final head.
Use the [template](../.github/PULL_REQUEST_TEMPLATE.md) and cover all stages,
including retired scopes, claims, source records, current certificates,
remaining limitations and ordered rollback points. Observe the
[contribution rules](../CONTRIBUTING.md#before-opening-a-pr) on evidence
and comments. Track hosted CI separately, refresh evidence for any
revision and leave approval and merge to the maintainers. Verify main
after a maintainer merge before relying on newly deployed checks.
