# Skill collection attribution

LeanAutoformalizationSkills by Scott Armstrong. The original collection is
licensed under CC BY 4.0. Third-party materials retain their stated licenses.
This collection is based on upstream commit
`ad66167fc8997111c3e227a50bdbca622ce69d20`.

LeanGeometry adapted the [architecture guidance](skills/lean-project-architecture/SKILL.md#mathematical-generality)
and the [workflow](skills/lean-workflow/SKILL.md), [search](skills/lean-search-discovery/SKILL.md),
[analysis](skills/lean-learnings/SKILL.md) and [statement audit](skills/lean-statement-audit/SKILL.md)
skills to cover justified generalization, specialization to the source
case and comparisons between distinct definitions.

LeanGeometry updated the [compile gate](skills/lean-orchestrator/scripts/pipeline/compile_gate.py)
to record the child status returned by `wait4` on the Python subprocess object.
The [compile gate tests](skills/lean-orchestrator/tests/pipeline/test_compile_gate.py)
close files and subprocess pipes and check for resource warnings in the gate's output.
The [landing test fixtures](skills/lean-orchestrator/tests/pipeline/test_land.py)
close their input files so resource warnings cannot affect error attribution.

LeanGeometry adds [geometry-research](skills/geometry-research/SKILL.md)
alongside the twelve upstream skills. Local orchestration changes include
strict warnings and stale-import feedback, package-aware build traces,
an opt-in package precheck,
conservative worker limits for incomplete or failed reports and support for
a separate read-only dependency snapshot in static and statement checks.
Regression tests include worker recovery and path dependency checks.

- [Upstream repository and revision](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/tree/ad66167fc8997111c3e227a50bdbca622ce69d20)
- [Collection license](LICENSE)
- [Third-party notices](THIRD_PARTY_NOTICES.md)
- [Provenance](PROVENANCE.md)
