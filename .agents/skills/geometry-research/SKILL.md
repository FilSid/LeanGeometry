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
checkout, pins and overlapping work. Run the nearest relevant client or
reproduce the reported blocker. If the gap has closed, follow its next
unmet use. Consult older logs only for missing context.
This skill operates within an active session. It cannot start another one.

Two parts of this workflow can also be requested on their own.

- **Routine development** handles a bounded lemma, repair or test directly.
  Check the change and its users. Skip roadmap work for a standalone task.
- **Formal acceptance** checks a specific claim at a specific revision under
  [the acceptance procedure](../../../docs/acceptance.md). A review alone
  leaves the work unchanged. Automatically return a certificate for each
  completed formalization milestone or assigned result, even a standalone
  proof in a fork. Follow the procedure above for a NOT READY report
  whenever evidence is missing. Keep internal lemmas in the same review.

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
   type through a narrow import. Distinguish direct reuse, a conversion
   and a new proof.
3. **Choose the next step.** Start from the user's prose or the current
   topic roadmap. Sketch any missing [milestones](../../../docs/acceptance.md#choosing-milestones),
   including significant intermediate results, in a few sentences.
   Keep the requested milestones and order. Trace a missing input to
   the result that needs it. Check other topics for shared work and
   link to the same target from subject and source. A precise statement
   and intended use can be reviewed while a prerequisite is open.
   Rely on that prerequisite only after checking
   the actual proof and its use. Keep shared witnesses together.
4. **Check each step before relying on it.** For repeated edits use the
   [shared strict checker](../../../docs/agent-feedback.md) with current
   imports, then test the intended client. Keep build products across
   sessions. [Restore a missing cached import](../../../docs/agent-feedback.md#recovering-a-cached-import)
   on demand and retry the client. Repair a failed
   prerequisite or work on an independent step. Recheck affected proofs
   and reviews when definitions or assumptions change. Prove auxiliary
   estimates instead of assuming them. Check the full conclusion, including
   any common choices or assembly step, before closing a goal. A conditional
   result leaves the original claim open. Keep placeholder proofs outside
   the library and its import chain.
5. **Continue.** Take the next justified step immediately. At a milestone,
   run formal acceptance, repair gaps within scope and resume if the
   requested goal extends further. Stop when the goal is met, a work limit
   is reached or no authorized, useful step remains. Identify any decision
   or missing evidence that blocks further progress.

At a milestone, blocker or transfer, update only changed facts in
[one short topic handoff](../../../roadmap/agent-workflow.md). State
the goal and its use, verified imports and results, rejected
routes, the exact gap and the next test. Link to evidence. Retry failed
searches or proofs when the inputs or approach change.

## Coordination and source proofs

Work alone by default. A large goal, a roadmap or an idle compiler
does not authorize parallel agents. On explicit opt-in, follow the
[team sizing and assignment rules](../../../roadmap/agent-workflow.md#p24-coordinate-around-mathematical-statements).
Coordinate [compiler capacity and integration](../../../docs/agent-feedback.md#parallel-work)
before dispatch. In solo mode leave independent review to a human or a
later independent session. Return NOT READY if the review is still missing.

Use the [LeanAutoformalizationSkills entries](../../INDEX.md) on demand.
Use `lean-search-discovery` for reuse. Apply the comparison criteria
from `lean-statement-audit` under the project's shared review standard.
Reserve its full audit procedure for claims covered by a frozen manifest.
For a complex source, use `build-proof-dependency-graph` only with approved
frozen Lean declarations and their manifest. Link a milestone to reviewed
source nodes by revision and ID when available. Preserve alternatives
there. Select a route within scope and check its Lean inputs separately.
Use `lean-orchestrator` for authorized coordination within the project's
checkout and integration rules. Project draft rules apply throughout.
