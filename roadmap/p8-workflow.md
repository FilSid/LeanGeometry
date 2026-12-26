# P8-W · Handoff, mathematical review and contribution

[Research roadmap](README.md) · [Working with agents](agent-workflow.md) · [Acceptance](../docs/acceptance.md)

**Planned.** Start W0 only on separate instruction, from the verified remote [P7-Final](p7-upstreams.md#p7-final)
checkpoint on the integration branch. Defer PR creation to the end
of P8.5 under the [publication decision](p7-upstreams.md#publication-decision). A new contributor
using a different client should be able to recover the task, distinguish
proved, restricted and open results, and submit evidence for the actual
code. A maintainer should be able to identify omissions and independently
test each claim using the repository alone.

Work through W0 → W1 → W2 → W3 → W4. Keep one current handoff here once
this phase starts. Follow the P7 rules for language, small tested commits,
milestone pushes, remote verification and interrupted work. Observe the
phase's authorization for pushes and PRs. Leave an executable check or an
independent review record for each step. Save examples and measurements
before changing the process. Replay the same specifications at W1–W3 and
use W4 to decide what stays. Review the [architecture changes](p8-architecture.md)
separately. Rely on changes to a trusted checker only after deployment
and retesting on the target branch.

## P8-W0 · Reconstruct the baseline

**First counterexample.** A client prints the axioms of a selected result.
The handoff claims that the entire library passed its transitive axiom
audit. Reject the broader claim. Keep the same output as a valid record
of the local check. Require the library audit for the wider scope.

Use [PR #29](https://github.com/FilSid/LeanGeometry/pull/29) as a historical
case only. Do not post to it, change it, approve it, merge it or complete
its proofs in P8. Reconstruct the frozen comparison from these revisions.

| Object | Revision |
| --- | --- |
| Base | `6230611fd2cc03ed4a32dbb502b2986fc4a7aa3f` |
| PR head after upstream synchronization | `0ac62b1cdb5c9513275c767c80c858b6d609f9ea` |

When both objects are available, compare with
`git diff 6230611fd2cc03ed4a32dbb502b2986fc4a7aa3f...0ac62b1cdb5c9513275c767c80c858b6d609f9ea`.
Record the current base, head, merge status and latest CI separately at
replay time. For each observation record its source, revision, impact and
whether it reproduces. Distinguish recorded history, verified objects and
unknowns. Preserve private materials outside the public record.

- **Scope and transfer.** Reconstruct the expansion from R63 to four
  theorems. Find the reviews, tests and issuance steps that did not expand
  with it. Trace what disappeared at pause, packaging and handoff. Save
  this scope change and the local audit counterexample as controls.
- **Revision trail.** The reported start was `dd0a3ff9`, the interruption
  was at `275404f7`, and a successor reported replaying the first 36
  patches to `a1970d4`. Distinguish `408ccc2` plus uncommitted edits,
  `3a8a8ec`, the synchronized PR head and the merge commit tested by CI.
  Compare commit IDs, trees, diffs and run records where available.
  Identical trees still have separate revision histories. Reconstruct
  parallel drafts, integration review, restart, incremental cache use and
  differences between the precommit tree and the PR. Use these for a
  recovery exercise, a run record, final revision review and fork preflight.
- **Roles.** Attribution of commit 45 differs between accounts of the work.
  Track authorship, replay, integration, PR creation and upstream sync
  separately. A byline cannot establish who operated a client or who
  reviewed independently. The assignment of model changes to work periods
  is unknown. Draw no model performance conclusions.
- **Historical outcome.** In [Lean CI #73](https://github.com/FilSid/LeanGeometry/actions/runs/51889948890)
  all three projects built successfully. The [certificate check](https://github.com/FilSid/LeanGeometry/actions/runs/51889948890/job/160460455994)
  rejected missing current evidence for the main library. At independent
  review the body lacked `Claim:` lines and `Certificate:` links. Preserve
  the earlier observation of CI still pending as a separate point in time.
  Keep build success, evidence rejection and outstanding per-claim
  mathematical judgments distinct.
- **Review.** Recheck each objection against the paper and frozen public
  interface. Count translations of one review once. Derive W2 examples
  and W3 rejection tests from these comparisons. Evaluate the main
  branch findings below separately, including KAWA proof-chain independence
  and the currency of evidence before merge.
- **Prior work.** Inspect the saved [source](https://github.com/FilSid/LeanGeometry/tree/61a81860f80d983dfd59dd83dbf190501ea47804)
  and [evidence](https://github.com/FilSid/LeanGeometry/tree/6a57bcc710c227dcd1a39c48564bc0e8c4f520c4/61a81860f80d983dfd59dd83dbf190501ea47804)
  for checks, migrations and recovery trials. Record conflicts with P7.
  Assess current tools before choosing guidance, tests or scripts.
  Reuse only applicable workflow fixes and tests here. Reserve
  architectural ports for P8.0.

### Main branch findings

For each row compare the historical base, saved architecture work and
P7 revisions. Link the first intervention, reproduction command or
review, evidence and open work. Classify historical risk, reproduced
defect and verified fix separately. Reuse working regressions.

| Finding | P7 responsibility | Later test and decision |
| --- | --- | --- |
| F1 · Mathematical coverage | P7.1a checks the radii, ε correction and genus in (10) and corrects overstatements. | W2 detects weakening by changing the radius interval. P9 treats a stronger proof separately from the documentation correction. |
| F2 · Certificate consistency | P7.1a checks private versus total counts, local axioms against the same library scope and conflicting providers, types or axiom sets for one target. | W3 rejects contradictions within and across reports. A pure upstream re-export with correct provider evidence must pass. |
| F3 · Omitted results | P7.1a compares changed public declarations, declared claims and certificate targets, including their set differences. | W3 exposes omitted main results and blocks delivery. Allow explained groups of helpers. Assess real effects even for a lock-only change. |
| F4 · Gaussian regression | P7.1a checks `GaussianDensityPublic`, `InitialGaussianPublic`, `GaussianAxioms` and `InitialGaussianAxioms` in [test/independent](../test/independent), plus a direct check of `continuousAt_chart_normalProjection`. | W3 verifies invocation records. Removing registration or changing the required name must cause the expected failure. |
| F5 · Local and hosted checks | P7.1a compares actual Lean commits, independent clients and issuance scope. | W3 tests a wrong compiler and skipped or failing clients. Issuance must identify CI-only checks. |
| F6 · Index drift | P7.1b verifies upstream examples against their intended declarations and maintains them through migration. | W3 rejects a shifted example even at an existing path. P8.5 repeats this after renaming and integration. |

## P8-W1 · Recover work across clients

1. In a fresh session and clean fork, follow [AGENTS.md](../AGENTS.md),
   [CONTRIBUTING.md](../CONTRIBUTING.md), [acceptance](../docs/acceptance.md),
   [agent workflow](agent-workflow.md) and [project skills](../.agents/skills).
   Note where a first-time contributor misses a requirement. Make one short
   entry reachable from the README, contribution guide and [PR template](../.github/PULL_REQUEST_TEMPLATE.md).
   Supply a manual route. Add a thin client entry such as `GEMINI.md`
   only after verifying the client loads it. Preserve existing contributor
   workflows and [skill credits](../.agents/UPSTREAM.md).
2. Keep a single lemma's handoff short. For several theorems list each
   paper part, quantifiers, assumptions, public import, expected result,
   owner, independent reviewer, open work and next test. On expansion,
   revise the list and check scope first. Mark outdated reviews. An R63
   certificate cannot cover four theorems. A reduction to an open lemma
   leaves its caller open.
3. Divide parallel work by mathematical interface. One integrator owns
   shared definitions, exports and status. Give each contributor isolated
   drafts or disjoint edits, explicit dependencies and return types.
   Recompile integrated code in the actual environment, run clients and
   check conflicts. Record rejected approaches and reasons. Distinguish
   finished assignments, passing drafts and passing integration.
4. Reuse the [checkpoint procedure](agent-workflow.md#p267-recover-interrupted-work).
   Separate baseline, unpushed commits, staged and unstaged edits, selected
   untracked drafts and running checks. Give toolchain, locks, cache
   origin, last verified object, commands, failures or interruptions,
   first unresolved mathematical goal and recovery steps. Use an
   authorized push or offline transfer. List anything still local.
   Exclude credentials and dependencies on private machine paths.

**Acceptance exercise.** Expand scope, interrupt verification and replay
patches so the SHA changes. A successor with no access to the original
directory or conversation must recover from the baseline, checkpoint
and repository instructions. Compare files, commits and check scope,
detect stale certificates and resume at the first unfinished action.
A damaged transfer must expose the missing items and preserve originals.
Report same-host recovery separately from a real second-machine trial.
Keep the latter unverified if a second environment is unavailable.

## P8-W2 · Fix the target before independent review

Before implementation, record the edition, printed page and part, given
objects, quantifier order, constant dependencies, conclusion and allowed
equivalences. Map each promise to its public import, full Lean type,
critical definitions, proof or gap, independent client and public wording.
Distinguish original scope, proved equivalent, restricted version, weaker
corollary, open and corrected. A precisely named partial result can stand
alone while the original goal stays open.

A reviewer independent of the proof chain first reads the paper and
task, writes the expected statement and constructs distinguishing examples.
Disclose any contribution to auxiliary lemmas. Inspect the candidate
definitions, public interface, dependencies and evidence next. Record
a judgment before consulting author reports and earlier audits. Replaying
a known answer is regression review. Reserve blind review for unseen
cases. A different session, model or translation cannot establish
independence.

Use [Ilmanen (1995)](https://arxiv.org/pdf/2601.21133) with the frozen
revision above and [source index](../papers/Ilmanen1995/README.md).
Prefer independent clients importing only the public entry and deriving
a prewritten goal from prewritten inputs. Never infer the expected return
type from the declaration under test. Read the paper independently for
semantic judgments. For each mathematical argument or executable example
state exactly which alternatives it separates. The trial can run without
importing all of PR #29 into the library.

| Case | Required distinction |
| --- | --- |
| R63 and regular fibers in Theorem 1(ii) | Check smoothness of each sheet, whether the whole support is one graph, and fiber count separately. Compare intersecting planes with coincident double planes for support, tangents and counts. Accept correctly stated local results. |
| Theorem 1(i) | Choose a uniform constant depending only on dimension and area bound before quantifying over flows, centers and scales. A threshold chosen after fixing a flow supports only a corresponding individual result. |
| Theorem 1, conformal branched immersion | Use the same filled space, map and exceptional set for proper surjectivity, conformal coordinates of that map, regular immersion, branch extension and parametrized equation. Separate concentration points from branch values. Continuous filling plus an unrelated Beltrami existence lemma is insufficient. Extending the punctured-disk map `z²/‖z‖` by zero at the origin illustrates why a radial law alone cannot establish differentiability at zero. |
| Theorem 1(iii) | The same choices of subsequence, time and radius must yield the specified region, smooth boundary and diffeomorphism. A genus bound alone is a corollary. A disk and an annulus have the same capped genus and different boundary counts. |
| Theorem 2 | Separate injectivity at every time, compact initial embedding and general possibly noncompact initial embedding. Supply only the paper's assumptions. Preserve the specified weak limit without adding compactness or embedding at every time. |
| Theorem 3, (10) · F1 | Compare area-ratio bounds on `[1,R]` and `(0,R]`, the correction `0 < ε ≤ 1` and the genus convention separately. A client given only the first range may not assume a bound at smaller positive radii. |
| Theorem 4, (11) | Accept an accurate extended-real inequality. Distinguish an infinite upper bound from integrability under a common finite bound throughout the interval. Check multiplicity and time endpoints. |
| Equation (23) | Check the graph at the specified scale, dependence of constants on ε and the coefficient of the quadratic height term. Label an estimate on an arbitrarily smaller neighborhood separately. A different proof route need not reproduce this lemma. |

**Exit test.** Accept a weaker result when labeled accurately and return
the same result for correction if advertised as the full theorem. Retain
positive controls against false rejection. Record what Lean detected and
what required independent reading. Align statement lists, README, source
indexes, module descriptions, knowledge map, progress and PR wording.
Correct any overstatement now and list missing proofs as research tasks.

## P8-W3 · Verify a contribution from a fork

**At start and delivery.** Check actual options with
`python3 scripts/check_contribution.py --help`. Preview paths with
`python3 scripts/check_contribution.py --plan PATH ...`. At delivery
refresh the destination and run the [branch check](../CONTRIBUTING.md#before-opening-a-pr)
with `--base upstream/main` or the current equivalent. Derive each
`--expect` from the task list and actual changes independently of supplied
reports. Provide each `--report` and the applicable package `--log`.
Reconcile the complete diff, affected projects, main results and F2–F5.
Demonstrate main library, independent package, prose-only and lock-only
changes separately.

**Run records.** For each check record expected scope, actual object,
command, exit status, log reference, environment and gaps. Separate static
scans, local `#print axioms`, strict builds and tests, library-wide and
topic-specific transitive axiom audits, independent mathematical review,
formal certificates, hosted CI and merge status. Mark unrun, skipped,
failed, interrupted and historically reused checks explicitly. Verify
actual execution of new registrations.

**Provenance.** Identify worktree state, commit, tree, base, PR head and
tested merge separately. Record actual `lean --githash`, locks, cache
sources and build logs. Distinguish incremental replay, clean downstream
tests and a cold source build. Check the saved architecture branch for
applicable provenance checks before porting any. Limit undocumented
shared caches to development. Obtain verifiable producer records under
[the current rules](../docs/acceptance.md#build-provenance) or rebuild
in isolation and preserve that isolation through issuance.

**Publication sequence.** At the final commit recheck, obtain independent
review and issue current certificates under the repository rules. Prepare
the title, scope, `Claim:` lines, head-specific reports and list of missing
links. After authorization and PR creation, post the required comments and
fill in `Certificate:` links. Keep acceptance pending while incomplete.
Recheck the actual body, comment origin, certificates and required `check`
on the same revision. Exercise fork approval, lack of write access and
later upstream sync. Identify maintainer-only actions. Never sign for
others or change branch protection.

**Changes.** A new head invalidates old certificates. Recheck and reissue
as required, reporting actual scope even after a final README edit. If
the base advances, recompute the diff and tested merge, then reconsider
affected checks and evidence. Recheck changes to the body, certificate
comments or CI scope. Record combinations tested and residual risk.
Maintainers decide any stricter merge policy.

**Exit tests.** In temporary repositories or sanitized fixtures exercise
an untouched PR template, a stale head certificate, omitted main result,
contradictory reports, a local audit advertised as complete, absent
producer logs and the F4–F6 failures. Check the rejection reason and a
corrected passing control for each. Preserve P7.0 large diffs, cross-package
renames and fork regressions. Label which cases the checker rejects,
which raise preflight warnings and which need reviewer judgment.

## P8-W4 · Measure independent recovery

Replay #29 for known defects, then run a small unseen transfer trial
with an independent successor. Seal expected decisions before the trial.
Exclude case designers and anyone who knows the answers from blind review.
Cover a complete valid result, a correctly labeled restriction, an
overstatement and a delivery missing evidence. Compare old and new
procedures with comparable tasks, acceptance targets and resources.
Avoid familiarity effects from repeating the same task with one person.

Use the [existing measurement method](agent-workflow.md#measuring-the-100-goal).
Record when the first scope error surfaced, misses and false rejections,
restart and recovery time, rework, independent review, integration, waits
and total time to an equally accepted result. Include failed attempts,
unmeasured items and environment differences. Count overlapping elapsed
time once. Agent count, lines, declarations or one success cannot
establish a general speedup.

**Before P8.0**, verify that known overstatements are detected at the
intended step, valid and restricted work passes for its actual scope,
and a successor can recover and locate gaps without the original chat.
Link the decisions and retests for F1–F6. Retain the smallest tested
changes to entry points, templates, acceptance guidance, scripts and
necessary project skills. Remove duplicate steps. Identify and complete
missing independent review or critical regressions. Record outstanding
cross-machine or long-term measurements separately. Ongoing statistics
need not delay integration. Preserve a reproducible baseline for P8.5.
