---
name: geometry-research
description: Use in LeanGeometry or a fork to start or resume formalization from a goal, plain-language roadmap, paper, textbook, lecture notes or Stack entry, or to develop or review a specific result.
---

# Geometry research in LeanGeometry

Follow the checkout's root `AGENTS.md`. **Continuous research** is the
default. A goal or source is enough. Find the relevant work, plan and
proceed within the request without waiting for a roadmap or a separate
start signal. For planning or discussion alone, answer without editing.
On resumption, start from the topic handoff. Check what changed in the
checkout, pins and overlapping work. If a closed goal still holds, return
its evidence. For open work, run the nearest relevant client or
reproduce the reported blocker. If the gap has closed, follow its next
unmet use. Consult older logs only for missing context.
This skill operates within an active session. It cannot start another one.

When preparing an upstream contribution, follow the [contribution guide](../../../CONTRIBUTING.md).
Identify the first reviewable claim, its intended client and independent
review needs early. Preview files with `--plan`. Choose the delivered main
names from the mathematical goal and actual diff before reading certificates.
Use `--expect` for those names, `--base` for the full branch and `--log`
for separate packages. Replay main clients only in a trusted checkout.
Keep the rest of the user's goal on the roadmap and continue in scope.

Two parts of this workflow can also be requested on their own.

- **Routine development** handles a bounded lemma, repair or test directly.
  Check the change and its users. Skip roadmap work for a standalone task.
- **Formal acceptance** checks a specific claim at a specific revision under
  [the acceptance procedure](../../../docs/acceptance.md). A review alone
  leaves the work unchanged. Automatically return a certificate for each
  completed formalization milestone or assigned result, even a standalone
  proof in a fork. Follow the procedure above for a NOT READY report
  whenever evidence is missing. Keep internal lemmas in the same review.
  As reviewer, reconstruct the target from the source first. Look for a
  characterization or equivalence before adding a distinguishing test.
  Check combined assumptions, shared witnesses and the
  [limits of the result](../../../docs/acceptance.md#limits-of-a-result).
  When [reusing analysis](../../../docs/acceptance.md#reusing-a-review),
  start with the diff and the existing client. If needed, [trace definitions
  behind a theorem](../../../docs/acceptance.md#locating-a-changed-definition)
  on trusted builds. Cite the original review and obtain a current verdict
  for a new head. [At intake](../../../docs/acceptance.md#receiving-a-contribution),
  reuse a sound independent review from the contributor. Check foundations
  and unresolved points in context. Return concrete gaps to the contributor.

## Continuous research

1. **Identify a useful result.** For a topic, choose a definition and a
   theorem or example that uses it. For a major theorem, work backwards
   from the exact conclusion. For source claims, locate the edition or
   revision, passage or Stack tag, and corrections. For a long source, use
   labels and proof spans to locate claims. Check the argument itself for
   implicit steps and the role of each citation. Obtain independent
   statement review and author confirmation before freezing key claims.
   While review is pending, pursue independent prerequisites.
2. **Check what exists.** Read the topic handoff, knowledge map and source
   index where available. Check overlapping work and accessible open PRs.
   Search pinned Mathlib, compatible dependencies and local modules by
   object, type and underlying operation. Try the candidate at the intended
   type through a narrow import. If an existing result covers the goal,
   use it directly and [remove the duplicate proof task](../../../roadmap/research-planning.md#when-new-evidence-changes-the-plan).
   Keep any requested source coverage visible. A hard-to-find call can
   go in the knowledge map. Plan only the missing conversion or proof.
   If upstream now covers a public result, [test its existing callers](../../../docs/architecture.md#when-a-public-name-helps)
   and preserve compatibility. Treat a result found only in a newer
   revision as a [candidate](../../../roadmap/agent-workflow.md#when-a-newer-dependency-might-help).
3. **Choose the next step.** Use the user's prose or one short topic
   roadmap. Link to it from the sources. Plan just far enough to choose
   a [first test](../../../roadmap/research-planning.md#how-much-to-plan).
   Preserve the requested coverage, order and proof requirements. You may
   promote a necessary intermediate result to a [milestone](../../../docs/acceptance.md#choosing-milestones)
   for its mathematical significance or independent reuse.
   When the next step is fixed, try it directly. Otherwise
   [work backwards](../../../roadmap/agent-workflow.md#choosing-the-next-proof-step)
   from its intended use along one viable route. Find the first missing
   input whose own prerequisites work. Prefer a test that could rule out
   the route, then a shared result. Review a statement early, use a proof
   only after testing it. Keep witnesses shared across all required conclusions.
4. **Check each step before relying on it.** For repeated edits use the
   [shared strict checker](../../../docs/agent-feedback.md) with current
   imports, then test the intended client. Keep build products across
   sessions. [Restore a missing cached import](../../../docs/agent-feedback.md#recovering-a-cached-import)
   on demand and retry the client. Repair a failed
   prerequisite or work on an independent step. Recheck affected proofs
   and reviews when definitions or assumptions change. Prove auxiliary
   estimates instead of assuming them. When a step recurs in new or existing
   proofs, search again for its underlying operations and try composing
   pinned results. Simplify within scope. Factor any remaining repetition
   with `lean-proof-patterns` at the [narrowest useful scope](../../../docs/architecture.md#when-a-public-name-helps).
   Check the original hypotheses and rebuild the affected callers together.
   Before closing a goal, verify the full conclusion, including any
   common choices or assembly step. A conditional result leaves the
   original claim open. Keep placeholder proofs outside the library
   and its import chain.
5. **Continue.** After reuse, a failed test or a change of ownership,
   revisit only affected choices. Continue with a needed step in scope.
   At a milestone, run formal acceptance, repair gaps within scope and
   continue if the requested goal extends further. At the agreed endpoint,
   [close only the accepted scope](../../../roadmap/agent-workflow.md#closing-a-roadmap)
   and stop. If a work limit is reached or no authorized, useful step
   remains, stop and identify any decision or missing evidence.

Update [one short handoff](../../../roadmap/agent-workflow.md) only when
facts change at a milestone, blocker or transfer. For ongoing work, state
the goal and its use, verified imports and results, rejected
routes, the exact gap and the next test. Link to evidence. Retry failed
searches or proofs when the inputs or approach change.

## Coordination and source proofs

Work alone by default. A large goal, a roadmap or an idle compiler
does not authorize parallel agents. On explicit opt-in, follow the
[team sizing and assignment rules](../../../roadmap/agent-workflow.md#p24-coordinate-around-mathematical-statements).
Coordinate [compiler capacity and integration](../../../docs/agent-feedback.md#parallel-work)
before dispatch. Keep short related proofs together. Test the common
interface once, give each shared fact one owner and send affected helpers
the checked use and its limits as soon as they can benefit. Recheck after
interface changes. When dispatching an independent reviewer, choose an
uninvolved agent with a fresh context (in Codex, `fork_turns="none"`).
Send the source version, passage or specification and scope first. Let
the reviewer derive the expected statement before sharing the implementation
and earlier verdicts. In solo mode leave independent review to a human or a
later independent session. Return NOT READY if the review is still missing.

Use the [LeanAutoformalizationSkills entries](../../INDEX.md) on demand.
Use `lean-search-discovery` for reuse. Apply the comparison criteria
from `lean-statement-audit` under the project's shared review standard.
Reserve its full audit procedure for claims covered by a frozen manifest.
For a complex source, use `build-proof-dependency-graph` only with approved
frozen Lean declarations and their manifest. Link a milestone to reviewed
source nodes by revision and ID when available. Preserve alternatives
there. Select a route within scope and check its Lean inputs separately.
Use the [proof reader](../../../examples/proof-view/README.md) on demand
for a significant result or teaching example. Compare meaningful steps
and keep the [reviewed scope](../../../docs/acceptance.md#reading-a-certificate-alongside-a-proof)
visible. Distinguish citations, available imports and actual Lean
dependencies. Never feed implementation evidence back into source
extraction or treat the comparison as a verdict.
Use `lean-orchestrator` for authorized coordination within the project's
checkout and integration rules. Project draft rules apply throughout.
