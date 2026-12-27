# Working in LeanGeometry

Every agent, including each reviewer, worker and successor, must read this
checkout's root AGENTS.md before working. From a subdirectory run
`cat "$(git rev-parse --show-toplevel)/AGENTS.md"`. If missing, stale or
ignored, pause that context until it has the current file. Give delegated
agents the same entry. Verify their first applicable action.

Start from the user's mathematical goal. Keep lookups, feedback and planning
requests read-only. For formalization here or in a fork, use
[geometry-research](.agents/skills/geometry-research/SKILL.md). Choose the
proof route and amount of planning to suit the problem. Carry the goal and
agreed scope through follow-ups. Check a lemma directly. For several results
[track promises and test the hardest call](roadmap/agent-workflow.md#choosing-the-next-proof-step)
before splitting work. On expansion reopen affected reviews and clients.

Use the current checkout unless asked for a worktree. Work solo unless the
user authorizes [parallel work](roadmap/agent-workflow.md#p24-coordinate-around-mathematical-statements).
Save costly work early. Keep drafts, placeholders and separate packages
outside the library and its imports.

## Mathematical generality

Reuse existing results. Generalize when the source, proof or a concrete
application warrants it. Preserve the intended hypotheses, quantifiers
and conclusion. Relate distinct notions by explicit results. Record the
source version, passage, corrections and coverage in its index.
For key formal deliverables, even solo,
start a [fresh independent source reviewer](docs/acceptance.md#independent-source-review)
in parallel as soon as authorized and feasible. Record the expected
mathematics before seeing the candidate or prior verdicts. Without that
review and author confirmation keep the claim unfrozen. Link the verdict
and revision.

Follow the [library layout and naming](docs/architecture.md#naming) and
[Lean naming conventions](.agents/skills/lean-naming-style/SKILL.md).
Preserve existing imports and names during [migration](roadmap/README.md#gradual-ilmanen-migration).
Keep the toolchain, Lake configuration and manifest pinned. Handle upgrades
separately. Preserve [skill attribution](.agents/UPSTREAM.md) and check
skill edits with `python3 .agents/scripts/verify_repository.py`.

## Verification

Use [strict checks](docs/agent-feedback.md#choosing-a-check) for the changed
code and its callers, including for ordinary research commits. Report scope
and gaps. For new public library results, test the intended type and
`assert_no_sorry` in `test/LeanGeometryTests/` and register the test in
`test/LeanGeometryTests.lean`. Test root compatibility separately.

At [delivery](docs/acceptance.md#when-to-start-acceptance), check the
source, real client, strict tests and transitive axioms. Link the independent
judgment for this revision and any limits in the existing review or index.
Keep incomplete work pending. Before a PR run
`python3 scripts/check_contribution.py --base origin/main` against the
current destination. Ordinary mathematics needs no certificate. Follow
[the package rules](CONTRIBUTING.md#packages-and-migrations) if prompted.
Require upstream CI. Preparation grants no permission to publish or merge.
