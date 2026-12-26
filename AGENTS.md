# Working in LeanGeometry

Start from the user's mathematical goal. Keep lookups, feedback and planning
requests read-only. For formalization here or in a fork, use
[geometry-research](.agents/skills/geometry-research/SKILL.md). Choose the
proof route and amount of planning to suit the problem. Carry the goal and
agreed scope through follow-ups. A lemma can be proved and checked directly.

Use the current checkout unless asked for a worktree. Work solo unless the
user authorizes [parallel work](roadmap/agent-workflow.md#p24-coordinate-around-mathematical-statements).
Save costly work early. Keep drafts, placeholders and separate packages
outside the library and its imports.

## Mathematical generality

Reuse existing results. Generalize when the source, proof or a concrete
application warrants it. Preserve the intended hypotheses, quantifiers
and conclusion. Relate distinct notions by explicit results. Record the
source version, passage, corrections and coverage in its index. Before
freezing a key claim, obtain independent statement review and author
confirmation. Link the review and revision.

Follow the [library layout and naming](docs/architecture.md#naming) and
[Lean naming conventions](.agents/skills/lean-naming-style/SKILL.md).
Preserve existing imports and names during [migration](roadmap/README.md#gradual-ilmanen-migration).
Keep the toolchain, Lake configuration and manifest pinned. Handle upgrades
separately. Preserve [skill attribution](.agents/UPSTREAM.md) and check
skill edits with `python3 .agents/scripts/verify_repository.py`.

## Verification

Use [strict checks](docs/agent-feedback.md#choosing-a-check) for the changed
code and its callers, including for ordinary research commits. Report scope
and gaps. Register public clients in `test/LeanGeometryTests.lean` and
test root compatibility separately. For each new public theorem, test the
intended type and `assert_no_sorry` in `test/LeanGeometryTests/`. For a
definition or structure, exercise its mathematical contract through a
registered client that distinguishes plausible mistakes. Include a direct
type check and `assert_no_sorry` when the client does not cover the name
or its intended type. The library audit checks every declaration. Formal
certificates still check every named target directly.

When finalizing mathematics, meeting an agreed delivery milestone or
[contributing results](CONTRIBUTING.md), start [formal acceptance](docs/acceptance.md#when-to-start-acceptance)
automatically. Require independent review, full verification and evidence
for the exact revision. Return NOT READY if evidence is missing. Every
change to `main` goes through a PR and upstream CI. Preparation grants
no permission to publish or merge.
