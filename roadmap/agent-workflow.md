# Building geometric knowledge with agents

[Research roadmap](README.md) · [Starter prompts](../examples/starter/README.md#working-with-an-agent) · [Project instructions](../AGENTS.md)

## P2.1 Continuous research with two supporting modes

A user can supply a goal, paper, textbook, lecture notes or a Stack entry.
The [research skill](../.agents/skills/geometry-research/SKILL.md) uses
that input to plan and work in any area of geometry. For a request to
plan or discuss only, stop at the requested plan or discussion.

### Choosing the next proof step

Use the [user's own words](../examples/starter/README.md#working-from-a-roadmap)
as a roadmap if they already describe a direction and a useful outcome.
Otherwise find or sketch a short plan and start work in the same session.
For a new theory, choose a useful definition and a result that uses it.
For a major theorem, work backwards from its exact conclusion. Plan just
far enough to choose a [first test](research-planning.md#how-much-to-plan).
No task table or separate start command is needed.

1. **Keep the destination fixed.** Respect the requested results, order,
   methods and exclusions. If the next proof is specified, try it. When
   the order is open, start with an unmet milestone that tests feasibility
   or supplies several others. Retain every assigned result, even if a
   shortcut finishes the last theorem first.
2. **Try the intended use.** Check the pinned statement, definitions and
   shared witnesses. If a verified result works, use it and continue.
   Otherwise identify the first missing input on one viable route. Follow
   prerequisites into another subject only as needed within scope. Keep
   alternatives separate. Review an exact statement while a proof is
   pending, but never use it as a proved premise.
3. **Choose work that can advance now.** Check overlap by mathematical
   content. A partial result, a proposed change or an unverified reference
   cannot discharge an obligation. Prefer a small test that could invalidate
   the route, then a shared prerequisite, then a short step the milestone
   needs. Name its consumer and the check that would let work proceed.
   Use **routine development** to do it. If blocked, check a different
   prerequisite within scope or explain the blocker. Reconsider only
   affected choices when a test, assumption or ownership changes.
4. Invoke **formal acceptance** at a delivered milestone. Return its
   [certificate or pending report](../docs/acceptance.md), address gaps
   and continue if the requested scope extends further. After acceptance,
   [close only the completed scope](#closing-a-roadmap). Stop at a budget
   limit, a substantive decision for the researcher or an evidenced
   impasse. State the gap if a claim remains open.

Both supporting modes are available directly. A small fix needs no
roadmap. A standalone formalization still receives a report. A review may
be read-only. This workflow runs inside an authorized agent session.
A roadmap file cannot launch jobs, change pins or authorize merges.

For example, the [unit component limits](../LeanGeometry/Ilmanen1995/GaussianUnitComponents.lean)
can be reviewed on their own. Ilmanen Theorem 1 still needs a common
subsequence and global assembly. Select the missing step from the roadmap
while keeping the two claims distinct.

## P2.2 Keep project rules short and load procedures on demand

| Decision | Owner |
| --- | --- |
| Scope, proof standards and required checks | [Project instructions](../AGENTS.md) |
| Next mathematical step and handoff | Agent with the current topic roadmap |
| Search, statement audit, source dependencies, proofs and coordination | [Existing skills](../.agents/INDEX.md) selected by the research skill |
| Import boundaries, visible names, builds, tests and axiom dependencies | [Executable checks](../.github/workflows/lean.yml) and [local tools](../docs/agent-feedback.md) |
| Fidelity, useful generality and reuse | [Shared criteria and independent verdict](../docs/acceptance.md) |

Use a program whenever it can reliably decide a question. Keep mathematical
judgment with the reviewer. Project draft rules apply when following the
[LeanAutoformalizationSkills (LeanAFskills)](../.agents/UPSTREAM.md)
[frozen declaration procedure](../.agents/skills/lean-orchestrator/SKILL.md).
Use the [statement comparison criteria](../.agents/skills/lean-statement-audit/SKILL.md)
early for key results. Only use the full manifest procedure for claims with
a frozen manifest. The graph skill needs approved frozen Lean declarations
and their manifest. The ordinary topic roadmap needs neither.

[Tau Ceti's agent instructions](https://github.com/TauCetiProject/TauCeti/blob/29f3df25f8ea30b06c34d3f8eeb97136f1b83b55/AGENTS.md#L1-L21)
separate project rules from the [worker prompt](https://github.com/TauCetiProject/TauCetiWorker/blob/0a537b46fbb44056370a0534cfc8ecfa13920c15/prompts/roadmap.md#L16-L25)
and review rubrics. A useful [test for extra hypotheses](https://github.com/TauCetiProject/TauCeti/blob/29f3df25f8ea30b06c34d3f8eeb97136f1b83b55/.github/pull_request_template.md#L44-L55)
is to ask whether the mathematics needs each one. A failed build after
removing it establishes only that this proof used it. Try to derive it,
find a counterexample or record the conditional result. Reviewers who find
duplication should point to a replacement and show how to use it.

## P2.3 Search, compare and prove the missing step

The roadmap guides the next proof. For a complex argument, link to the
reviewed source graph by revision and node when available. Distinguish
steps required together from alternative routes. If only the conclusion
is requested, another proof may establish the same statement under the
same hypotheses. If the assignment includes the original argument,
account for that argument separately. Keep any source gaps visible.
See the [worked roadmap](gmt-and-mcf.md#first-joint-theorem) and the
[proof reader](../examples/proof-view/README.md). The [design notes](research-planning.md)
explain why a separate task filter and claim service remain deferred.

1. **Specify the goal.** Identify the source edition and location where
   applicable, the exact assumptions, and a theorem or example that will use
   the result. For key claims, follow the independent statement review and
   author confirmation in the project instructions before freezing them.
2. **Check for existing work.** Start with the [knowledge map](../docs/knowledge-map.md#topic-and-source-index)
   and nearby modules. Search the pinned libraries by object and conclusion,
   including intermediate steps. Check active work and open PRs for overlap.
   Test a candidate at the intended type with a narrow import. Distinguish
   direct reuse, a missing conversion and a missing theorem.
3. **Prove only the gap.** Put reusable mathematics under its subject.
   Check that specialization recovers the original statement. Keep a
   counterexample when it explains why similar definitions differ. If a
   proof needs an extra hypothesis, keep the original claim open.

A reviewer can check a precise statement and its intended use while a
proof input is missing. For example, [the first marginal formula](research-planning.md#weight-of-a-smooth-slice)
works for a smooth slice if the plane map is almost everywhere measurable
with respect to induced area. Position measurability follows from smoothness.
The actual tangent map still needs verification. Test the assembled conclusion
separately. No extra status fields are needed.

### When a newer dependency might help

The [path-length exercise](../examples/starter/README.md#continuous-research)
reduces to a pinned Mathlib lemma. The [first variation decomposition](gmt-and-mcf.md#first-variation)
has a candidate in a newer Tau Ceti revision. Only the first is immediately
available. A decision to upgrade dependencies belongs in a separate change.

For discussion, identify the work saved and the smallest caller that
could decide the question. Compare the candidate's Lean version, resolved
Mathlib commit, shared packages and required imports with the current
ones. A missing path calls for a search for the actual declarations.
This comparison can stop early, with the working pins intact.

If an upgrade is requested and the shared pins still fit, start by changing
just the provider in a separate trial. If Lean or Mathlib must move,
choose a compatible set of fixed revisions and isolate the
[new build products](../docs/toolchain-migration-v4.36.0.md).
In either case retest [joint imports](../test/independent/PaperLibImports.lean)
and the intended use. Preserve [public callers](../docs/architecture.md#when-a-public-name-helps).
Before adoption, run the [existing checks](../.github/workflows/lean.yml)
on the proposed lock and [revisit affected mathematics](../docs/acceptance.md#reusing-a-review).
Keep the previous working revision available for rollback.

## P2.4 Coordinate around mathematical statements

**One lead works in one checkout by default.** Use parallel agents only
on request. For substantial parallel work, aim for seven helpers alongside
the lead unless the user specifies another number. Count the lead in a
team total. Limit assignments to useful, independent work within available
slots and the user's budget. If fewer helpers can run, say how many and
why. Keep short proofs and tightly coupled steps together. Add helpers
only for ready work. When a task ends or proves redundant, reassign its
helper to another ready step or release them.
Adjust [helper and compiler limits](../docs/agent-feedback.md#parallel-work)
separately.

Base assignments on [LeanAFskills](../.agents/skills/lean-orchestrator/references/packets.md#cutting-a-packet).
Before dispatch, check active and queued work and any accessible open
or recently merged PRs. Following [Tau Ceti and Formal Papers](#sources-for-the-workflow),
check who owns the target and search by declaration name and file path.
Compare the actual statements even when the names differ.

1. **Try the shared part once.** Before splitting similar proofs, run a
   small representative client with the common imports and strict checks.
   Check the hypotheses, quantifier order and conclusion against the
   intended use. Split where each part can advance and be tested on its
   own. If two conclusions need the same subsequence, give its construction
   one owner and pass it explicitly to both proofs, or keep them together.
2. **Give each missing fact one owner.** Agree on the statement,
   verified inputs, client, files and budget, or assign a specific
   read-only question. Helpers test their own steps in disjoint files
   and return evidence or the precise gap.
3. **Share what changes another proof.** As soon as a result checks, send
   its narrow import and exact typed use to the helpers who need it.
   Explain why it applies and what remains unproved. Label tentative
   leads and verify them before use. Share evidence of a failed route
   if it will spare someone the same attempt.
   If a client needs a stronger lemma, show its owner the failing use
   before starting a second proof. The lead coordinates any interface change.
   When an import, definition, assumption or pin changes, alert affected
   helpers and recheck those uses before relying on them again.
4. **Check the whole claim.** The lead [integrates the proofs](../docs/agent-feedback.md#parallel-work)
   and tests the original client with all shared choices. Keep routine
   exchanges in the session. Update the [existing handoff](#p26-leave-a-short-usable-handoff)
   only with findings needed to resume. A reviewer who took no part in
   the proof checks the combined result. This can happen in a later session.
   Acceptance stays pending until the review passes.

For parallel work, use existing logs to include available [timing and
resource data](#measuring-the-100-goal) in the milestone update. Note
what caused rework and how to avoid it next time. No extra form is needed.

For example, in the [varifold trial](#first-parallel-proof-trial) one
message from the lead could have helped three proofs.

> With [`LeanGeometry.GMT.Varifold.Basic`](../LeanGeometry/GMT/Varifold/Basic.lean)
> imported, `Measure.map_add V W measurable_fst` proves the weight formula
> for a sum because weight is the pushforward by the first projection.
> That projection needs no Borel assumption. Check for an
> unused section variable in the other weight formulas too. Restriction
> to an open set still needs a way to prove that set measurable.

This goes to the affected helpers immediately. A routine warning needs no
permanent entry. If a reusable result emerges, publish its checked import
and application once in the [knowledge map](../docs/knowledge-map.md).

## P2.5 Verify the exact claim

Apply the [shared criteria](../docs/acceptance.md#one-standard-for-both-readers)
from the first statement. Check foundational definitions early. Review
each deliverable at its actual scope and reuse [unaffected analysis](../docs/acceptance.md#reusing-a-review)
when the revision changes. Link the same evidence at delivery and on
the PR. [At intake](../docs/acceptance.md#receiving-a-contribution),
check coverage and resolve specific doubts. See the [worked example
of a change in scope](mathematical-review.md#restricting-a-varifold)
and [P6 integration tasks](mathematical-review.md#p6-follow-up).

## P2.6 Leave a short, usable handoff

Keep each fact in one place. Link to it elsewhere. At a milestone, blocker
or transfer update only changed facts on the current topic roadmap. Skip
the update if the next contributor would learn nothing new. Five questions
guide the handoff without requiring a form. What is the goal and
who needs it? What can we reuse? What has been ruled out and why? Where
is the gap? Which lemma or test should come next? Link to the details.

| What the next contributor needs | Where to look |
| --- | --- |
| Current goal, why it matters, one next lemma and how to check it | [Topic roadmap](gmt-and-mcf.md#resuming-the-tangent-plane-problem) |
| A usable declaration and its narrow import | [Knowledge map](../docs/knowledge-map.md#topic-and-source-index) |
| Original statement, corrections and remaining assumptions | [Source index](../papers/GMT-stack/README.md) |
| A working example or counterexample | [Focused client](../test/LeanGeometryTests/TangentConeCompat.lean) |
| Revision, reviews, verification and earlier attempts | [Research history](../docs/research-progress.md) |

Record a failed route only when it changes what to try next. A counterexample
rules out a precise implication. An unsuccessful search records the scope
searched and what would justify retrying it. Check the current declaration
and relevant pins before relying on an old status. A new contributor should
be able to resume from the roadmap without rereading the entire history.

Two practices help keep the records small.

- [Mathlib checks indexed names](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/scripts/check-yaml.lean#L27-L55)
  in a compiled environment. Our [optional check](../scripts/check_knowledge_map.py)
  tests the local topic table with each advertised import in isolation.
- Keep corrections such as
  [Ilmanen Theorem 3](../papers/Ilmanen1995/README.md) with the source claim.
  Use the knowledge map to locate the result and link to the correction.

### Closing a roadmap

Link the final declarations and [independent acceptance](../docs/acceptance.md)
certificates in the existing handoff. If assigned only the first milestone,
stop there and leave later milestones open. Close the roadmap only when
all its goals have passed acceptance. Stop adding steps to completed goals.
Link any requested extension as a separate goal. Reopen only the affected
work if new evidence invalidates an accepted claim or its verification.

### Returning to a topic

On a new request to continue, check the latest handoff against the current
sources, dependency pins and work in progress. If the assigned goal is
already closed and the evidence holds, return the result. Otherwise try
the next test within scope. If the
result already exists, verify it and move to the next unmet use. If the
test fails, distinguish a [missing build product](../docs/agent-feedback.md#recovering-a-cached-import)
from a changed statement or an open mathematical problem. Revisit only
the evidence affected by the change. Continue within the current request.

When inspecting a partial clone, search the pinned files first. For a
local-only Git object lookup, use `GIT_NO_LAZY_FETCH=1` to avoid fetching
unrelated history. A missing local object says nothing about other revisions.

**Deferred until the roadmap is reliable across sessions.** Revisit
unattended launches after fresh agents can consistently recover a useful
task, avoid duplicate work and stop at the agreed boundary. A future host
would need explicit scope and budgets, a way to claim and release work,
recovery from interruption and a stop control. A handoff grants no
permission to start a job, publish work or merge a branch.

## Measuring the 100× goal

See the [proof editing experiment and deployment assessment](../docs/agent-feedback.md)
for repeated edits, first loads and the difference between diagnostics
and acceptance.

Measure elapsed time from setup through acceptance of the same mathematical
result under the same review standard. Include dispatch, failed attempts,
integration, review and repairs. Track verification waits, coordination,
repeated searches and duplicate fixes separately from new proof work.
Count overlapping waits once. When comparing one lead with a team, keep
the compiler limit fixed. Report total agent time, compiler CPU time and
any available subscription usage separately.

Start with a local repair, a topic handoff and a theorem review. Use
comparable tasks, the same hardware and dependency pins, and separate cold
and warm runs. Record the median and range across repetitions. For a handoff,
check whether a fresh contributor finds the usable theorem, the rejected
route and the next proof obligation without help.

A 100× reduction in elapsed time requires removing 99% of the baseline
time. If verification accounts for half of it, eliminating all verification
waits could at most double throughput at fixed resources. Compare full
acceptance with full acceptance and local feedback with local feedback.

### First parallel proof trial

At [508ac15](https://github.com/FilSid/LeanGeometry/commit/508ac1576473d212e32b95106320dfc66216407e)
we tested three independent pairs of lemmas over
[varifold weight and local finiteness](../LeanGeometry/GMT/Varifold/Basic.lean).
Show how weight behaves under restriction to a smaller open set,
addition, and mapping a finite measure to positions and planes. For
each operation prove the corresponding `IsOn` property. The one shared
client adds the mapped measure to a local varifold, then restricts the
sum. Its position and plane maps are almost everywhere measurable,
and positions lie in the original open set almost everywhere.

One fresh agent solved all three pairs first. Then three fresh agents
each solved one pair without reading other solutions. The arms used the
same signatures, prebuilt imports, two compilation slots and final
client. Independent review reran both files with warnings fatal and
checked the seven statements and standard axioms. Neither trial entered
the main library.

| One warm run per arm | One prover | Three provers |
| --- | ---: | ---: |
| First worker start to passing joint client | 61.68 s | 56.37 s |
| Sum of worker windows before joint check | 60.16 s | 110.85 s |
| Joint check including assembly | 1.49 s | 1.54 s |
| Lean invocations including retries and client | 6 | 7 |
| Failed invocations | 2 | 3 |
| Total gate wait | 0.006 s | 0.007 s |
| Total compiler CPU time | 10.30 s | 11.34 s |

Workers started 16.40 s apart from first to last. With only 0.007 s of
gate wait, there was little time to recover by adding compile slots.
All three workers repaired the same unused `BorelSpace E` warning.

We replayed those proofs separately from the timing experiment. Using
`measurable_fst` with the original section variables reproduced three
warnings. One common proof via `continuous_fst.measurable` preserved the
fixed signatures. With the interface open to revision, the three weight
formulas and addition of local varifolds needed only `MeasurableSpace E`
for the ambient measurable structure. The other three results used
`OpensMeasurableSpace E`. The original Borel client still passed. This
shows why [sharing a checked use](#p24-coordinate-around-mathematical-statements)
can also prompt a review of the assumptions. We did not time that change.

These times exclude common setup, dispatch before first start, separate
review and formal delivery. Worker windows include waiting and are not
billed usage. The single observation, fixed order and warm caches leave
the effect of varying agent count uncertain. Repeat in alternating order
on larger independent tasks before choosing a higher concurrency limit.

### First local observations

At [5d58514](https://github.com/FilSid/LeanGeometry/commit/5d58514a86dbfcc08eda4eb906f0dc36d5e5fd1f)
with Lean 4.36.0 and warm dependencies, we ran
`lake env lean -DautoImplicit=false -DwarningAsError=true <file>`
three times per unchanged file in the same workspace.

| File | Median | Range |
| --- | --- | --- |
| [Starter example](../examples/starter/GeometryStarter.lean) | 4.05 s | 3.90–6.36 s |
| [Tangent-plane client](../test/LeanGeometryTests/TangentConeCompat.lean) | 4.53 s | 4.28–5.52 s |

These runs measure local feedback only. The [follow-up](../docs/agent-feedback.md)
includes edits to actual proofs and controls for diagnostic failures. A first
handoff trial found the half-plane obstruction and the next lemma from
the roadmap without the original conversation. It also exposed the need to
separate almost-everywhere existence from measurable choice.

## Sources for the workflow

- **LeanAutoformalizationSkills by Scott Armstrong.** [Proof tasks and handoffs](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/blob/ad66167fc8997111c3e227a50bdbca622ce69d20/skills/lean-orchestrator/references/packets.md#L7-L59)
  give each worker a bounded problem. [Interface amendments](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/blob/ad66167fc8997111c3e227a50bdbca622ce69d20/skills/lean-orchestrator/references/packets.md#L61-L71)
  go back to the producer with the missing conclusion. The [build pipeline](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/blob/ad66167fc8997111c3e227a50bdbca622ce69d20/skills/lean-orchestrator/references/build-and-landing-pipeline.md#L289-L365)
  needs separate setup. Our [CI](../.github/workflows/lean.yml) checks the
  skill collection. It does not deploy a scheduler or a shared compiler.
- **DeepMind Formal Papers and PaperLib.** [Search and separation of reusable results](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/AGENTS.md#L13-L30)
  support handing off a standalone mathematical statement. A [worked source index](https://github.com/google-deepmind/formal-papers-2024/blob/ddfd8d4fc6153b3db68d4d48a269a10cba85e6a3/arxiv/2407.14091/README.md#L55-L81)
  connects one paper to both shared and paper-specific proofs. The
  [overlap check](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/scripts/pre_commit.py#L1899-L1921)
  warns about paths in a snapshot of open PRs. [Name and file matches](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/scripts/open_claims.py#L262-L278)
  suggest where to check the mathematics for overlap.
  The
  [formalization skill](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/.agents/skills/formalize/SKILL.md#L39-L64)
  checks for vacuous hypotheses and default values. The [annotation validator](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/scripts/check_annotations.py#L16-L25)
  checks references and declaration locations. Mathematical agreement still
  needs review.
- **Tau Ceti.** The [worker prompt](https://github.com/TauCetiProject/TauCetiWorker/blob/0a537b46fbb44056370a0534cfc8ecfa13920c15/prompts/roadmap.md#L3-L26)
  connects prerequisites to a milestone. Its [target claims](https://github.com/TauCetiProject/TauCetiWorker/blob/0a537b46fbb44056370a0534cfc8ecfa13920c15/prompts/roadmap.md#L28-L40)
  avoid duplicate work. In one session the lead can assign each gap directly.
  Its optional [target selection](https://github.com/TauCetiProject/TauCetiWorker/blob/0a537b46fbb44056370a0534cfc8ecfa13920c15/tauceti_worker/targets.py#L470-L477)
  requires completed prerequisites and [excludes partial work](https://github.com/TauCetiProject/TauCetiWorker/blob/0a537b46fbb44056370a0534cfc8ecfa13920c15/tauceti_worker/targets.py#L253-L280)
  from completion. The [review rubric](https://github.com/TauCetiProject/TauCetiReview/blob/eeddcfde3c314377cd57a589244165f45d5cb51e/rubrics/reuse.md#L8-L39)
  asks reviewers to find actual substitutes for duplicated work. The
  [progress instructions](https://github.com/TauCetiProject/TauCetiProgress/blob/07b1a6ba97fc8d6b21094c6f9e21d654b6b5cd9c/progress/prompts/status.md#L14-L26)
  call for checking historical gaps against current code.
