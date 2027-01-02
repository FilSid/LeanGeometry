---
name: geometry-research
description: Use in LeanGeometry or a fork to start, resume, review or deliver mathematical work from a goal, source or roadmap.
---

# Geometry research in LeanGeometry

After the [project rules](../../../AGENTS.md) use the relevant
[skill](../../INDEX.md) directly or [lean-workflow](../lean-workflow/SKILL.md)
for general routing.

- **Review** — Follow the [independent stages](../../../docs/acceptance.md#independent-source-review).
  Reserve the full [statement audit](../lean-statement-audit/SKILL.md) for manifest-bound claims.
- **Lead or solo** — [Resume](../../../roadmap/agent-workflow.md#returning-to-a-topic)
  at the first gap. [Track multiple claims](../../../roadmap/agent-workflow.md#choosing-the-next-proof-step).
  Reopen affected reviews and clients on expansion.
- **Proof** — Try the caller first, then [Megaloogle](../../../docs/premise-search.md#pick-the-next-call)
  `python3 scripts/research.py search find 'terms' --context` or `show NAME --context`.
  Fall back to [Lean search](../lean-search-discovery/SKILL.md).
  Save drafts in `.research/drafts`. Use the [session](../../../docs/research-setup.md#proof-feedback)
  for incremental feedback. Test the use with
  [strict checks](../../../docs/agent-feedback.md#choosing-a-check).
- **Worker** — Give ID, export, import, use at file and line, checks, gap
  and available revision directly in the final reply. Skip acknowledgments
  and completion messages. Interrupt only to unblock work now.
- **Delivery** — [Acceptance criteria](../../../docs/acceptance.md#when-to-start-acceptance).
