# Working in LeanGeometry

Every agent, including reviewers and successors, must first read this
checkout's root AGENTS.md. From a subdirectory run
`cat "$(git rev-parse --show-toplevel)/AGENTS.md"`. Native loading counts.
Reuse it in the same context while current. If missing, stale or ignored,
pause that context until restored. Verify the first applicable action.

Keep advice, planning and lookup requests read-only. Carry the goal,
scope and proof order through follow-ups. Work solo in this checkout
unless authorized otherwise. For formalization here or in a fork use
[geometry-research](.agents/skills/geometry-research/SKILL.md).
For new research follow the [local setup](docs/research-setup.md) in this
checkout. The lead prepares the required imports, runs one shared session
for trusted provers and stops it before writing build products. Keep blind
review separate. Do not resume paused research during setup.

One command from the root reads the skill and the relevant
[instructions](roadmap/agent-workflow.md#returning-to-a-topic).
Replace TOPIC with the roadmap file or its directory. Omit it when
there is no roadmap. Omit `--item T12` for a self-contained assignment.

- Lead — `python3 scripts/focus.py --role lead TOPIC`
- Worker — `python3 scripts/focus.py --role worker --item T12 TOPIC`
- Independent reviewer — `python3 scripts/focus.py --role reviewer` without topic or inherited chat.

Lead or solo with a topic roadmap — after **every** compression, first run
`python3 scripts/focus.py --current TOPIC` and read both the research goal
and current task, even if the summary seems complete. Reconcile with the
latest user instructions and verify the saved state before acting.
Keep the [checkpoint](roadmap/agent-workflow.md#p26-leave-a-short-usable-handoff)
current as decisions change. Save costly work before switching or waiting.
For a known dependency, read its ID with `python3 scripts/focus.py TOPIC ID`.
Reuse the checked call while its premises hold. Resolve missing binders
or witnesses [at the caller](docs/premise-search.md#recover-a-known-interface)
before editing. Expand the source wherever the mathematics requires it.
Workers resume their assignment. Reviewers stay within their review stage.
Keep drafts, placeholders and separate packages outside the library and its imports.

## Mathematical generality

Reuse existing results. Generalize when the source, proof or a concrete
application warrants it. Preserve the intended hypotheses, quantifiers
and conclusion. Relate distinct notions by explicit results. Record the
source version, passage, corrections and coverage in its index.
For key formal deliverables the lead or solo prover starts
[fresh independent source review](docs/acceptance.md#independent-source-review)
in parallel as soon as authorized and feasible. Record the source
expectation before seeing the candidate and the initial judgment before
prior verdicts. Keep claims unfrozen until review and author confirmation.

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
