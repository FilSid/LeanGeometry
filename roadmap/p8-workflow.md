# P8-W · Handoff, mathematical review and contribution

[Research roadmap](README.md) · [Working with agents](agent-workflow.md) · [Acceptance](../docs/acceptance.md)

## Current task

**2026-12-26 UTC · W4 in progress.** P8 started at `1b92fe2e`.
[Independent reviews and controls](p8-results.md#rechecks-at-the-frozen-trial-revisions)
are recorded. Use the updated North head `a2eeac03`. Preserve the
source producer at `fd2c16d3`, check the pinned compiler, all logs and
products before any reuse. Complete strict production and issuance
for each trial, rehearse the corrected submissions locally and retest
the registration change with built products. W4 remains open until
formal delivery. Then proceed to P8.0. Keep W3 smoke separate from the
joint run in P8.4. One PR after P8.5. No P9 or merge.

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
  `git show origin/refactor/p7-upstreams:roadmap/p8-workflow.md`.
  Reconcile with the checkout, running work and evidence. Ordinary
  contributors keep the [short handoff](agent-workflow.md#p26-leave-a-short-usable-handoff).

## Approved sequence

The aim is for a newcomer with a repository and a plain-language
mathematical task to find the source, prove and check the intended result,
recover after interruption and submit a compliant PR within granted
authority. Maintainers must be able to find omissions and test each
claim independently. Leave direction, key decisions and merge to the researcher.
Test our workflow against actual failures. Improve discovery, command
feedback and early mathematical checks before adding recurring work.

Earlier guidance allowed different entry paths and reviewer arrangements
for solo work. The handoff trial left the model unspecified. Missed evidence and scope
changes prompted four decisions. Every agent must read AGENTS.md. Key
formal work requires a separate source reviewer even for a solo prover.
W4 requires a real cross-model transfer. P8.4 requires joint hosted
verification before retirement. These requirements govern the work
ahead. The existing tools and deployed checks have not changed.

Proceed in order through W0 → W1 → W2 → W3 → W4, then
[P8.0 through P8.5](p8-architecture.md). Keep a single current handoff.
Use the [P7 rules](p7-upstreams.md#publishing-and-resuming) for English
public work, small tested commits, milestone pushes and remote readback.
At each milestone link the checked revision, results, gaps, rollback and
next unchecked action. Keep unrelated authorized work moving when a
check or resource is pending. Never count missing evidence as a pass.
Retain an executable check or independent review for each change and
remove unhelpful new steps at W4. Rely on a new trusted checker only
after deployment and retesting on the target branch.

Follow [Plan A](p7-upstreams.md#publication-decision). Open one cumulative
PR only after P8.5 passes. Leave approval and merge to maintainers.
P9 needs separate authorization.

## P8-W0 · Reconstruct the baseline

**First counterexample.** A client prints the axioms of a selected result.
The handoff claims that the entire library passed its transitive axiom
audit. Reject the broader claim. Keep the same output as a valid record
of the local check. Require the library audit for the wider scope.

**Recover the baseline.** Read the [historical dispositions](#historical-dispositions)
and their evidence. Compare the first process audit and #27 archive, the
independent audit of historical main, the two saved follow-up branches,
deployed main and P7-Final. Use each available primary record. Report
missing or private inputs as such. The #29 handoffs and frozen diff
supply additional cases. Treat reported actions, verified results and
unknowns separately. Keep earlier trials as controls, with their limits.

**Observe first.** In a clean P7 checkout give a new participant the
natural-language task, normal resources and authorization boundaries.
Keep the navigation checklist with the observer. Test clients with and
without automatic repository instructions. Record the first missed
obligation before giving one pointer. Measure assisted recovery separately.
Reserve unseen tasks for W4. Do not infer what someone read from an
incomplete log.

For each case identify the existing rule or check, what happened, the
earliest useful feedback and a valid control. Distinguish an undiscovered
entry, unclear action, inadequate check, mathematical error and resource
or permission limit. Save baseline costs and observable outcomes before
making changes. Replay the same cases at W1–W3.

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
  architectural ports for P8.0. Compare the 106 earlier targets with
  the 107 delivered in 27 main reports plus a separate Starter report.
  The earlier revision had 26 main reports.
  Preserve retrospective verification as such and keep the limitation
  on 5,299 cache archives visible. Distinguish client timings from
  research time, and test prior behavior examples alongside PR #29.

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

**One mandatory entry.** Every lead, solo prover, worker, reviewer and
successor must find and read the current root [AGENTS.md](../AGENTS.md)
before substantive work and follow its applicable instructions.
Keep the short route there. Link it from the README,
[contribution guide](../CONTRIBUTING.md) and [PR template](../.github/PULL_REQUEST_TEMPLATE.md).
Retain [project skills](../.agents/skills), [credits](../.agents/UPSTREAM.md)
and a manual route. Point to the [focused check](../docs/agent-feedback.md#choosing-a-check)
or [formal delivery](../docs/acceptance.md#when-to-start-acceptance) at
the point of use. Improve existing command feedback first.

1. Test clean starts from the root, subdirectories and forks. Verify
   actual loading for each supported client and version, including
   [Claude](../CLAUDE.md) and [Copilot](../.github/copilot-instructions.md)
   pointers. Exercise clients for GPT, Claude, Gemini, Qwen, DeepSeek and
   others as available. Test missing, stale and ignored instructions.
   Prefer native loading. Add a thin redirect only where tested and
   necessary. For managed launches and delegated contexts, supply the
   current file explicitly if needed. If loading fails, block substantive
   work in that context and direct it to open the root file. Verify recovery and
   the first applicable action, including honoring a read-only request.
   Label manual, unverified and unsupported paths honestly. A file in
   Git cannot compel an arbitrary external client. Check observable
   compliance at delivery. A read acknowledgment alone proves nothing.
2. A single lemma needs no new tracking file. For multiple results link
   each source part, assumptions, quantifiers, import, expected result, owner,
   independent reviewer, remaining gap and next use from existing work.
   On expansion reopen affected promises, flag stale reviews and retest callers.
   R63 evidence cannot cover four theorems. A reduction to an open input
   stays open. At the first sign of key work for formal delivery, apply
   [early source review](#independent-source-review) immediately.
   Fit checks into start or expansion, assignment or interface
   change, transfer and delivery as needed. Link existing records.
3. Before expensive parallel work, try the hardest connection with inputs
   its actual caller can supply. Keep common choices together. Confirm
   delegated scope and give each worker a bounded result, dependencies,
   expected type and disjoint edits. One integrator owns shared definitions,
   exports, state and rebuilds. Share failed calls and amendment reasons.
   Check conflicts, recompile in the target environment and test callers.
   Distinguish finished jobs,
   passing drafts and passing integration. Keep special manifest procedures
   for applicable frozen work. Delegate proof work only as authorized.
   Permission for independent review alone does not authorize a proof
   team or publication.
4. Reuse the [checkpoint procedure](agent-workflow.md#p267-recover-interrupted-work).
   Derive revision, edits and checks from Git and logs. Include the base,
   unpushed commits, staged and unstaged files, selected untracked drafts,
   running checks, toolchain, locks, cache origin, last verified object,
   commands, failures, interruptions and recovery steps in an authorized
   transfer or offline bundle. Keep the topic note to missing context, unresolved
   promises, pending delivery and the first unchecked use. Identify
   local-only material. Exclude credentials and private paths.

**Acceptance exercise.** Expand scope, interrupt verification and replay
patches so the SHA changes. A successor with no access to the original
directory or conversation must recover from the baseline, checkpoint
and repository instructions. Compare files, commits and check scope,
detect stale certificates and resume at the first unfinished action.
A damaged transfer must expose the missing items and preserve originals.
Report same-host recovery separately from a real second-machine trial.
Keep the latter unverified if a second environment is unavailable.

## P8-W2 · Verify fidelity to the original source

### Independent source review

For a key mathematical task intended for formal delivery, require a
**separate agent in a fresh, independent context** to judge fidelity to
the original source. This applies equally to a solo prover and an
orchestrated team. As soon as delivery intent is recognized, launch this
review in parallel as early as authorization and resources permit.
Reassess on expansion or promotion of exploratory work. Align the entry,
skills, contribution guide and [review guidance](../docs/acceptance.md#issue-the-result-automatically)
with this rule during W1–W2. Keep human review and author confirmation
where required. Bundle routine helpers with their caller. A reviewer
may cover related claims in one pass. Exploratory lemmas alone require
only the existing focused checks.

Before implementing a source claim, the prover records the intended
statement and passage in the existing index. Keep that interpretation
out of the independent reviewer's initial inputs.

1. **Independent expectation first.** Supply only standing instructions,
   the original request, primary source, applicable errata and agreed
   decisions. Isolate the reviewer from inherited chat, proposed types,
   implementation, solution hints, author reports and earlier verdicts.
   Record the edition, passage and expected use before exposure. Specify given
   objects, hypotheses, quantifier order, dependencies of constants,
   shared choices, full conclusion and allowed equivalences.
2. **Then compare.** With that expectation fixed, inspect the candidate
   definitions, full types, instances, proof dependencies and clients.
   Require a real call for every delivered result using the original
   inputs. Check shared witnesses in a joint conclusion. Reuse an
   adequate characterization, consumer or equivalence proof. Add the
   smallest distinguishing example or weaken an isolated copy only
   where doubt remains. A different proof may meet the target unless
   the task specifies the argument.
3. **Judge and reconcile.** Record an initial judgment before consulting
   author reports or previous reviews. Then address every material
   objection and issue an independent verdict for the actual revision.
   Resolve differences using the passage, an explicit derivation or a
   failed use. Escalate only unresolved mathematical choices. Reopen
   affected comparisons when the source, definitions or claims change.

Require independent statement review and author confirmation before
freezing a key claim. A prover, integrator responsible for that proof,
or contributor to its helper chain cannot supply its independent verdict.
Disclose participation. Replace a reviewer who implements a fix or saw
the candidate before recording the expectation. A second session, model
or translation alone cannot establish independence. If parallel launch
is unavailable, arrange an isolated independent agent as soon as
authorized and feasible. Delivery intent alone grants no permissions.
Without that review keep the affected freeze and formal delivery
**NOT READY**. Continue authorized independent work. Test both execution
modes, including unavailable review, leaked context and attempted self-review.

Use the existing source index, client and review record. Link the printed
page and part to the public import, expected type, critical definitions,
proof or gap and public claim. Distinguish original scope, proved equivalent,
restricted version, weaker corollary, open and corrected. An accurately
named partial result can stand alone while the original goal stays open.

### Source fidelity controls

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
Correct overstatements in scope and list missing proofs as research
tasks. Keep historical PRs and their records intact.

## P8-W3 · Verify a contribution from a fork

**At start and delivery.** Check the intended destination, publication
rights and independent review capacity early. Run the W2 review when
due. An access gap blocks only the affected action. Keep the exact
materials recoverable, including a ready-to-submit package if publication
rights are missing.

Check actual options with
`python3 scripts/check_contribution.py --help`. Preview paths with
`python3 scripts/check_contribution.py --plan PATH ...`. At delivery
refresh the destination and run the [branch check](../CONTRIBUTING.md#before-opening-a-pr)
with `--base upstream/main` or the current equivalent. Derive each
`--expect` from the task list and actual changes independently of supplied
reports. Provide each `--report` and the applicable package `--log`.
Reconcile the complete diff, affected projects, main results and F2–F5.
Demonstrate main library, independent package, prose-only and lock-only
changes separately.

Compare promises with actual work even when a result was never started.
Reconcile delivered results, declared claims and current evidence. Reuse
[interface comparison](../docs/public-interface.md) for public interface changes,
dependency pins, migrations and unresolved coverage. Review unchanged
signatures with changed meanings. Explain grouped helpers. Block delivery
on unresolved material gaps. A green check on supplied names alone cannot
find missing promises.

Use existing tools first. Previews and failures must give no instructions
to publish. Offer validated claim lines only after a successful branch
check. Keep any compact retirement claim for the PR and verify its full
expansion and each provider locally. Exercise body, comment and receipt
sizes and readback at realistic volumes. Preserve compatibility with the
deployed certificate format. Reuse facts already present in Git or logs.
Give the affected object, unmet requirement and next action on failure.

**Run records.** Reuse logs and batch shared checks at one clean revision.
For each check retain expected scope, actual object,
command, exit status, log reference, environment and gaps. Separate static
scans, local `#print axioms`, strict builds and tests, library-wide and
topic-specific transitive axiom audits, independent mathematical review,
formal certificates, hosted CI and merge status. Mark unrun, skipped,
failed, interrupted and historically reused checks explicitly. Verify
actual execution of new registrations.

**Prior intake fixes.** Reuse the [intake findings](https://github.com/FilSid/LeanGeometry/blob/6a57bcc710c227dcd1a39c48564bc0e8c4f520c4/61a81860f80d983dfd59dd83dbf190501ea47804/intake-review.md).
Bind the reviewed build decision and digest once per shared run. Verify
actual strict producer evidence. A positive label with arbitrary text
cannot establish it. Prevent unreviewed cache overrides or restores during
verification. Exercise historical parsing and failed batch behavior.
Reject repeated input claims and repeated retirement tokens. Distinct
mappings may share a target. Preserve each package and provider check
before comparing their union. A shared target must still satisfy the
deployed rule against collapsing different historical names. Preserve
distinct upstream reuse imports.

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
comments or CI scope. A comment-only edit may leave an earlier run in
place. Record combinations tested and residual risk.
Maintainers decide any stricter merge policy.

**Exit tests.** In temporary repositories or sanitized fixtures exercise
an untouched PR template, a stale head certificate, omitted main result,
contradictory reports, a local audit advertised as complete, absent
producer logs, ambiguous review provenance and the F4–F6 failures.
Check the rejection reason and a corrected passing control for each.
Preserve P7.0 large diffs, cross-package
renames and fork regressions. Label which cases the checker rejects,
which raise preflight warnings and which need reviewer judgment.
Test candidate behavior directly and separately from current main.
Rehearse authorization, publication and remote readback with fixtures
until the single cumulative PR window.

### Joint CI for P8.4

In W3 validate a temporary read-only hosted workflow on explicitly
selected pushes to `refactor/p7-upstreams`. Test triggering and isolation
before relying on it. Use a distinct job name and concurrency group.
Leave the required PR check, its triggers and branch protection intact.
A branch-only workflow cannot assume manual dispatch is available.

- Independently verify the workflow contents and the fetched trusted
  main SHA. Use that policy with full history. Never trust the previous
  development push or fall back to the candidate as policy. Run candidate
  builds in isolation without secrets, persisted credentials or write
  access. Keep trusted evaluation separate from candidate execution.
- Confirm the head, tested tree, expected projects, exact commands,
  results and complete logs against the run ID and attempt from outside
  the job. Reject mismatched revisions, omitted jobs and partial logs.
  Distinguish this rehearsal, the local cumulative comparison with
  ordered base and head parents, and the final hosted PR result.
- Require actual passing hosted evidence for the frozen coexistence
  revision in P8.4. No early PR or certificate verdict. An unavailable
  rehearsal holds the dependent retirement and final publication open.
  Continue independent work. Remove the temporary trigger in P8.5.

## P8-W4 · Measure independent recovery

Replay #29 and the archived exercises as known controls. Seal the
expected decisions for unseen work before the trial. Exclude designers
and anyone who knows the answers from blind evaluation. Use fresh
participants without navigation hints. Cover a complete valid result,
an accurately labeled restriction, an overstatement and a delivery
missing evidence. Small controlled variants may cover individual errors.

**Required cross-model handoff.** At least one end-to-end trial must
transfer a genuinely unseen mathematical task between two distinct
models. The first starts from the repository and a plain-language task,
does real Lean work and stops at an unfinished step. A new agent using
a different model must recover using the ordinary handoff and repository
alone, locate what remains, advance the proof and reach the same formal
delivery standard. Require the independent W2 reviewer, full checks,
current evidence and a submission-ready contribution. Exercise the PR
steps with fixtures only. The successor is a contributor, never the
independent judge of that work.

Record the actual models, roles and isolation in the trial evidence.
Two sessions of one model or two aliases do not qualify. Prioritize
capable non-flagship models where available, including as coordinators.
Seek coverage across vendors and clients. If no distinct pair is
available, leave W4 open and continue independent checks. A specified
model, a particular vendor pairing, a second machine and longitudinal
statistics are separate measurements. Mark untested configurations.

Compare the earlier and revised workflows on equivalent tasks with the
same acceptance criteria. Match the model or ordered model pair, total
resources, tools, access and cache conditions within each comparison.
Use independent participants to avoid familiarity effects. Compare
workflow versions within solo and coordinated modes before drawing
conclusions about orchestration.

Use the [existing measurement method](agent-workflow.md#measuring-the-100-goal).
Record when the first scope error surfaced, misses and false rejections,
restart and recovery time, rework, independent review, integration, waits,
extra user interventions and total time to an equally accepted result.
Separate agreed research decisions from avoidable assistance. Observers
collect measurements from ordinary artifacts. Include failed attempts,
unmeasured items and environment differences. Count overlapping elapsed
time once. Agent count, lines, declarations or one success cannot
establish a general speedup.

**Before P8.0**, verify that known overstatements are detected at the
intended step, valid and restricted work passes for its actual scope,
and the required cross-model handoff reaches formal delivery without
the original chat. Fix and retest missed obligations or false rejections.
Link the decisions and retests for F1–F6. Retain the smallest tested
changes to entry points, templates, acceptance guidance, scripts and
necessary project skills. Drop duplicate work and unhelpful new steps.
Retain a new burden only for demonstrated safety or delivery benefit.
Identify and complete missing independent review or critical regressions.
Record outstanding cross-machine or long-term measurements separately.
Ongoing statistics need not delay integration. Preserve a reproducible
baseline for P8.5.

## Historical dispositions

The planning review reconciled **104** items on 2026-12-26. Each ID has
one disposition at the P7 baseline. A later test keeps the same ID.
Record the new revision, evidence, remaining gap and rollback point in
the relevant milestone. No additional form is needed for a contribution.
Counts describe individual findings. They carry no mathematical verdict.

Use the ID prefix to recover the source and the row to locate the test
or decision. Keep private reviews and working records outside the repository.

- **H** · The first process audit, [P6 and PR #27 evidence](https://github.com/FilSid/LeanGeometry/blob/6a57bcc710c227dcd1a39c48564bc0e8c4f520c4/README.md),
  [published environment trial](https://github.com/FilSid/LeanGeometry/blob/6a57bcc710c227dcd1a39c48564bc0e8c4f520c4/6230611fd2cc03ed4a32dbb502b2986fc4a7aa3f/README.md)
  and earlier [measurements](agent-workflow.md#measuring-the-100-goal).
- **S** · [Saved source and evidence](p8-architecture.md#historical-branches-and-evidence).
  Compare the [intake review](https://github.com/FilSid/LeanGeometry/blob/6a57bcc710c227dcd1a39c48564bc0e8c4f520c4/61a81860f80d983dfd59dd83dbf190501ea47804/intake-review.md),
  [tooling review](https://github.com/FilSid/LeanGeometry/blob/6a57bcc710c227dcd1a39c48564bc0e8c4f520c4/61a81860f80d983dfd59dd83dbf190501ea47804/tooling-review.md), [migration review](https://github.com/FilSid/LeanGeometry/blob/6a57bcc710c227dcd1a39c48564bc0e8c4f520c4/61a81860f80d983dfd59dd83dbf190501ea47804/migration-review.md),
  [fingerprints](https://github.com/FilSid/LeanGeometry/blob/6a57bcc710c227dcd1a39c48564bc0e8c4f520c4/61a81860f80d983dfd59dd83dbf190501ea47804/abi/validated.tsv), [coverage](https://github.com/FilSid/LeanGeometry/blob/6a57bcc710c227dcd1a39c48564bc0e8c4f520c4/61a81860f80d983dfd59dd83dbf190501ea47804/coverage.md)
  and [trials](https://github.com/FilSid/LeanGeometry/blob/6a57bcc710c227dcd1a39c48564bc0e8c4f520c4/61a81860f80d983dfd59dd83dbf190501ea47804/trials.md) with the actual final trees.
- **F, M** · The independent audit of [historical main](https://github.com/FilSid/LeanGeometry/tree/6230611fd2cc03ed4a32dbb502b2986fc4a7aa3f)
  sampled #27. See [F1–F6](#main-branch-findings), the [source indexes](README.md#start-from-a-source)
  and [KAWA review disclosures](../papers/Tosatti-KAWA/docs/IndependentReview.md).
- **P** · [P7 verification at the baseline](https://github.com/FilSid/LeanGeometry/blob/5ef2f37e9f3cdfe76b5ac2f723e99c003f747487/docs/p7-verification.md),
  [deployed policy](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/scripts/retirement.py)
  and [migration obligations](../docs/package-retirement.md).
- **R** · The [frozen #29 comparison](https://github.com/FilSid/LeanGeometry/compare/6230611fd2cc03ed4a32dbb502b2986fc4a7aa3f...0ac62b1cdb5c9513275c767c80c858b6d609f9ea),
  the historical CI run cited in W0 and related regressions. Reproduce R10 separately
  at the P7 baseline with the [branch check](../scripts/check_contribution.py),
  `--base a6d0c393 --expect PDE.brunn_minkowski` and no reports.
- **L** · Open work from the process and main audits, the saved trials,
  [P7 limits](../docs/p7-verification.md#cumulative-interface-review)
  and the [later research sequence](gmt-and-mcf.md#p9-research-sequence).
  Deferral grants no new authority and cannot excuse an affected P8 check.

### Resolved in P7 · 15

| ID | Scope | Decision and follow-up |
| --- | --- | --- |
| H23 | P6 still shown as active | The P7 index placed P6 in history. Keep its replay links when advancing the handoff. |
| S07 | Temporary bootstrap and 3,000-path limit | Deployed full Git comparison uses trusted base policy and both diff scopes. Preserve parent order, fork, missing-object and registration tests. |
| F1 | Scope of (10) | Disclosure separates the two radius intervals, ε correction and genus. W2 retests the distinction. L01 owns the stronger proof. |
| F2 | Certificate consistency | Counts, local axioms, types and provider conflicts are checked on the branch. In W3, test both readers and a valid upstream use. |
| F3 | Coverage comparison | P7 compared actual exports, claims and evidence. W3 must still surface undeclared promises under H11. |
| F4 | Gaussian clients | P7 registered four independent checks and a named projection check. In W3, remove a registration or change a name to test detection. |
| F5 | Compiler and client parity | The issuer checks the actual compiler and main clients. In W3, detect skipped checks and identify CI-only tasks. |
| F6 | Sample drift | P7 verified 17 active references. In W3, test shifted names. In P8.0, recheck 13 driver references. Retest after integration in P8.5. |
| P01 | OpenGA and Qin | The branch maintains ten and 120 modules respectively and retires both adapters. Preserve mappings, provider evidence and logs. |
| P02 | PaperLib | The pinned 48-module closure is local and opt-in. Retain explicit import and default dependency tests. |
| P03 | Two elliptic endpoints | Six PDE modules restore Brunn–Minkowski and positive-time Gaussian Poincaré. In P8.1, retest coordinates and scaling. |
| P04 | Codimension-one unit tangents | Keep the almost-everywhere result for measurable countably rectifiable sets in open Ω, n ≥ 2, with finite area on compact subsets of Ω. See L03. |
| P05 | Equal-dimensional area formula | Keep the RemovableSingularity application, multiplicity and noninjective cases. L05 covers a different identification. |
| P06 | Retirement and large diffs | The #31 policy covered 27,680 real paths at P7-Final. Recount at each new comparison. Report 50,000 and 100,000 synthetic paths separately. |
| P07 | P7-Final evidence | At `5ef2f37e` the local delivery covered 93 targets, 11 main certificates and seven package reports. Issue anew at final delivery. |

### Assigned to P8-W · 31

| ID | Scope | Decision and follow-up |
| --- | --- | --- |
| H01 | Strict build provenance | In W3, verify producers, inputs, compiler and strict logs once per batch or rebuild in isolation. See H24. |
| H03 | Timing of #27 handoff | In W3, present gaps before merge. In P8.5, distinguish pre-merge review, maintainer action and retrospective verification. |
| H05 | Plan versus delivery | In W1, link the earlier 106 targets and 26 reports to the final 107 and 27 plus Starter. Keep one active handoff. |
| H11 | Missing main claims | In W3, compare request to results and changes to claims and certificates, including lock-only changes. F3 supplies the comparison tool. |
| H13 | Acknowledgment wording after #28 | In W1, reconcile the saved README correction with current credits. Preserve P7 source links and H02. |
| H15 | Maintenance and research cost | In W0, retain elapsed and aggregate effort separately. In W4, include setup, failed attempts, review and intervention. |
| H17 | Hosted results and equal trees | In W3, identify actual tested objects, replacement test merges and skipped runs, including prose-only changes. |
| H18 | Proof reader and dependency views | In W4, assess optional uses, distinguish type from proof dependencies and consolidate repeated timings. Test replacements first. |
| H19 | Draft safety and shared feedback | In W1, exercise recovery with one build owner. In W4, measure bounded parallelism, queue and feedback costs on actual tasks. |
| H21 | Incomplete historical observations | In W0, distinguish reproducible objects, earlier reports and unknowns. Verify what earlier reviews covered at their own revisions. |
| S02 | Build decision at issuance | In W3, bind the reviewed decision and digest to the run. Reject unsupported positive labels, wrong revisions, contradictions and damaged logs. |
| S03 | Automatic artifact restoration | In W3, keep isolation through the last issuance step. Detect unexpected downloads and recheck provenance. |
| S04 | Mathlib cache redirection | In W3, adapt the four environment controls in the saved CI script. Test overrides without changing the approved source. |
| S05 | Duplicate input and legitimate shared targets | In W3, reject repeated raw claims or tokens. Verify each mapping and provider before comparing the union. Preserve distinct upstream entries. |
| S06 | Intake guidance and batch evidence | In W1, link the route. In W3, preserve readable old reports, shared verification, individual clients, atomic failure and visible remaining duties. |
| S18 | Unit tangent continuation | In W1, try intact and damaged transfers including dimension zero. In W4 and P8.5, treat the one-host proof as a known control. |
| S20 | Intermediate test counts | In W0, distinguish the 91-test review from the final 92 plus six checks and the later cache changes. |
| M08 | Base or evidence changes after CI | In W3 and P8.5, recheck the latest combination. Comment edits alone may leave old CI results visible. |
| P09 | Hosted verification before a single PR | In W3, test an isolated read-only route. In P8.4, verify coexistence on a real hosted run. In P8.5, remove the temporary trigger. |
| P11 | Large PR body | In W3, test compact claims, expanded targets and providers, comment sizes and receipts. One simulated `Claim:` line per distinct name took 63,066 characters including line breaks, before other prose. |
| R01 | R63 expanded to four theorems | In W1, reopen affected obligations at expansion. In W2, compare actual conclusions with all public descriptions. |
| R02 | Parallel drafts failed at assembly | In W1, attempt the real caller first, especially common indices, varying bad balls and target disk coverage. |
| R03 | Interrupted work and replay | In W1, distinguish drafts, replayed commits, trees, final head and tested merge. Locate the first unchecked use and stale evidence. |
| R04 | Local axiom check overclaimed | In W0, keep the local success and reject the global inference. In W3, compare claimed scope with the run. |
| R05 | Theorem 1 | In W2, distinguish sheets, support, uniformity, extension of the same map and the required region and diffeomorphism. |
| R06 | Theorems 2 and 3 | In W2, test initial embedding alone, the specified limit and radius assumptions. Accept accurately labeled restrictions. |
| R07 | Theorem 4 and (23) | In W2, distinguish extended-real bounds from finite integrability. Test endpoints, scales and coefficients. |
| R08 | Inferring expected types from the candidate | In W2, use a prewritten consumer. Test a genuine weakening and a justified equivalent implementation. |
| R09 | Fork access and actual PR content | In W1, preserve delivery gaps. In W3, rehearse denied access, unchanged template, missing evidence and remote readback. |
| R10 | Premature publication prompt | In W3, suppress copy instructions in preview and on failure. Omitting reports at P7-Final rejected eight scopes but still printed the prompt. |
| R11 | Attribution and independence | In W0, mark missing evidence and count each review once. In W4, measure actual independent work without inferring historical model performance. |

### Assigned to P8.0–P8.5 · 22

| ID | Scope | Decision and follow-up |
| --- | --- | --- |
| H07 | Broad varifold imports | In P8.0, preserve the proper immersion theorem, measure the remaining Ilmanen closure and test narrow entries independently. |
| H08 | Smooth MCF imports paper proofs | In P8.0, port chart and variation foundations. Remove three Ilmanen dependencies from the smooth entry and one from Basic. |
| H09 | Root versus opt-in imports | In P8.0–P8.1, account for the 28 of 1,544 modules outside the root closure. In P8.5, verify access and audit coverage separately. |
| H10 | 27 local targets with behavioral coverage only | In P8.0, review every name in the coverage record. Test type, name stability and behavior independently. |
| H16 | #27 replay inventory | In P8.0, check the 103 local names, four upstream uses and Starter through real clients at the new revision. |
| S11 | Analysis, geometry and flow extraction | In P8.0, preserve the chain rule, trace convention, arbitrary velocity, flow specializations and derivative assumptions at cutoff zeros. |
| S12 | Surface and rectifiability extraction | In P8.0, check multiplicity, stationarity, density and cone assumptions. Distinguish strong and approximate tangents. |
| S13 | 11 sources and ten destinations | In P8.0, recompute the inventory. The 79 historical comparisons omit theorem proof bodies. Recheck private uses, instances and axioms. |
| S14 | Implicit imports and registration | In P8.0, test the six final clients, old paths, narrow imports, root and real consumers independently. Reconcile F6 on driver changes. |
| S15 | Behavioral tests | In P8.0, port the positive-dimensional atom, affine Brakke probes and zero-curvature endpoints. Preserve named checks. |
| S16 | Restricting strong tangents | In P8.5, replay the cone and measurable subset example. Check lower density separately. |
| S17 | Surface first variation | In P8.1 and P8.5, test the projection and trace comparison. Keep integrability and finiteness on compact sets explicit. |
| M01 | Huisken and Gaussian conventions | In P8.0 and P8.5, preserve normal projection, full trace, sign, squares, time scale and initial limits. |
| M02 | GMT and weak flow interfaces | In P8.1 and P8.5, preserve multiplicity, boundary examples, density assumptions, endpoint tests and the one-way whole-space PaperLib comparison. |
| M03 | Q-valued results | In P8.5, run DLSMain and DLSIntrinsic. Preserve the common trace, exponent, representative and singular set conclusions. |
| M04 | KAWA scope | In P8.2, remap all 52 historical items, corrections, partial results, counterexamples and open goals along with the negative class supplement. |
| M05 | KAWA mathematical strength | In P8.3, test Lemma 2.1 and Proposition 6.4 from the original inputs, including components, signs, factors and quantifier order. |
| M06 | Review of auxiliary proofs | In P8.0, identify participation along both proof chains. In P8.2–P8.3, obtain missing independent verdicts before retirement. |
| M07 | Kernel checks versus table checks | In P8.0, establish baselines for both projects. In P8.4, port direct and external replay, inspect timeouts and identify independent recompilation separately. |
| P08 | Compat ownership | In P8.0, inventory all 19 modules. In P8.1, split conversions and independent mathematics, including six PDE modules. Test old and new clients. |
| P10 | Parent and child ownership | In P8.0, map 1,728 public rows by owner and module, and each of 200 text clients. In P8.4, verify both transitions and cumulative deletion. |
| R12 | Slow proofs and numbered Closure files | In P8.5, measure integrated bottlenecks before splitting. Leave the historical PR untouched. |

### No longer applicable · 10

| ID | Scope | Decision and follow-up |
| --- | --- | --- |
| H02 | Historical attribution inquiry | Closed by scope decision. Keep credits, third-party terms and Apache 2.0 for original contributions. |
| H04 | Stale merge status | The archive index at `6a57bcc7` records the actual merge and main CI. Preserve earlier snapshots. |
| H12 | Earlier language drift | Corrected in the delivered tree. Keep English for public work and preserve historical records and originals. |
| H14 | Missing first start of LG4 | The later archive records a successful new task on the released configuration at `6230611f`. Its scope excludes physical host independence. |
| H22 | Fixed team, mode, full runs per edit or second account | These former proposals add routine cost or fail to establish independence. Use scoped checks and a genuinely independent reviewer. |
| S01 | Wholesale port or inherited acceptance | The saved work was locally tested with open provenance. Resolve overlaps by group and preserve both historical branches. |
| S08 | Old sparse collector and candidate bootstrap | They predate the complete trusted reader. Port only compatible fixes from the saved branch. |
| S09 | New certificate format for shared builds | Existing batch issuance supports shared work. Preserve the format read by deployed main. |
| S10 | Reapplying the draft-loss patch | The shared workspace already has the protection. Retain the recovery regression. |
| S19 | Known solutions as blind tasks | The archived transfer proof and #29 are known controls. Reserve unseen work for W4. |

### Deferred with reasons · 26

| ID | Scope | Reason and condition for revisiting |
| --- | --- | --- |
| H06 | Early Beam, reuse and LG4 measurements | Raw experiments are incomplete. Recover the originals or repeat under matched conditions before quoting gains. |
| H20 | First start of a future environment | A future release needs its own authorized update and independent first run against the actual merged revision. |
| H24 | Missing producer diagnostics for 5,299 archives | Only original producer records could close the historical gap. A new build covers its own inputs only. |
| M09 | Stricter branch rules and approval counts | Maintainers control this policy and its rebuild cost. Leave protections intact. |
| L01 | Stronger (10) | P9 must address the original radius hypothesis, ε range and genus separately. Correcting the description did not prove it. |
| L02 | Full original Huisken and DLS review | Obtain missing primary material and commission full coverage separately. Review affected P8 work at its own milestone. |
| L03 | General codimension and measurable selection | P9.1 addresses generality beyond the current realization. Upstream alternatives still have version and finiteness constraints. |
| L04 | General first variation decomposition | P9.1 needs a construction beyond the existing definitions and special cases. |
| L05 | Embedded area and Hausdorff measure | P9.1 needs a Gram area comparison beyond the equal-dimensional formula. |
| L06 | GMT-stack Proposition 14.6.2 | P9.1 needs area, variation and transport for closed embedded flows. Keep broader comparison separate. |
| L07 | Remaining Ilmanen proofs | From P9.2 pursue the global arguments of Theorems 1, 2 and 4. P8 extracts foundations only. |
| L08 | Further weak-flow theory | P9 and later research must address representatives, test classes, density, translated examples, converse directions, compactness and regularity. |
| L09 | Full Qin archive | Unselected modules have incomplete chains and source limitations. Reaudit on activation. The Poisson closure needed in P8 is due in P8.0. |
| L10 | 44 old Gaussian interpolation entries and dimension zero | The replacement covers agreed positive-dimensional endpoints. Extend separately on demonstrated demand. |
| L11 | Toolchain changes | A new compiler would change the comparison baseline. Require a separate upgrade trial and authorization. |
| L12 | Future PaperLib entries | Recheck missing entries at the next upstream change. Preserve today's pinned selection. |
| L13 | Physical second-host transfer | Repeat when independent hardware is available. This cannot waive W4's cross-model handoff. |
| L14 | Long-term or 100× speedup | Accumulate comparable independently accepted results and reuse data before extrapolating. |
| L15 | Replacing local tools with future upstream features | Wait for available equivalents and compare regressions, compatibility and cost. |
| L16 | Documentation site and doc-gen4 | Existing links suffice for P8. Revisit with a deployment need and operating authority. |
| L17 | Citation metadata and persistent identifiers | CITATION.cff, DOI, Zenodo and ORCID require separate publication and attribution decisions. |
| L18 | GitHub Releases | Release policy, versions and publication authority belong to a separate release. |
| L19 | Additional academic contributor roles | Revisit under a separate governance decision. Preserve current attribution. |
| L20 | Knowledge database, complex API or permanent scheduler | Existing tools cover current needs. Require a demonstrated gap and maintenance capacity. |
| L21 | Digital review signatures | Identity and trust changes need separate governance. Keep current review and comment provenance checks. |
| L22 | Protected off-site archive | Storage, retention and access require a separate arrangement. Preserve existing branches, manifests and offline copies. |
