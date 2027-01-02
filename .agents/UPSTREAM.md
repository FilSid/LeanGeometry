# Skill collection attribution

LeanAutoformalizationSkills by Scott Armstrong. The original collection is
licensed under CC BY 4.0. Third-party materials retain their stated licenses.
This collection is based on upstream commit
`ad66167fc8997111c3e227a50bdbca622ce69d20`.

LeanGeometry adapted the [architecture guidance](skills/lean-project-architecture/SKILL.md#mathematical-generality)
and the [workflow](skills/lean-workflow/SKILL.md), [search](skills/lean-search-discovery/SKILL.md),
[analysis](skills/lean-learnings/SKILL.md) and [statement audit](skills/lean-statement-audit/SKILL.md)
skills to cover justified generalization, specialization to the source
case and comparisons between distinct definitions. The architecture and
search references link to the maintained Lean Blueprint repository and
describe its optional role in presenting annotated proof sketches.
The [source graph checker](skills/build-proof-dependency-graph/scripts/proof_depgraph.py)
now reports dangling dependencies and routes without crashing during
reachability analysis. Invalid graphs still fail validation.

LeanGeometry updated the [compile gate](skills/lean-orchestrator/scripts/pipeline/compile_gate.py)
to record the child status returned by `wait4` on the Python subprocess object.
The [compile gate tests](skills/lean-orchestrator/tests/pipeline/test_compile_gate.py)
close files and subprocess pipes and check for resource warnings in the gate's output.
The [landing test fixtures](skills/lean-orchestrator/tests/pipeline/test_land.py)
close their input files so resource warnings cannot affect error attribution.
LeanGeometry changed [shared worktree sync](skills/lean-orchestrator/scripts/pipeline/pool.py)
to preserve directories, symlinks and unreadable files when the branch
deletes a path. Git handles matching deletions directly. The
[tests](skills/lean-orchestrator/tests/pipeline/test_pool.py) cover both
a replacement directory and a fresh draft during a failed fast-forward.

LeanGeometry adds [geometry-research](skills/geometry-research/SKILL.md)
alongside the twelve upstream skills. The [search rules](skills/lean-search-discovery/SKILL.md#local-search-rules)
allow a project's local index and checked callers. The
[orchestrator](skills/lean-orchestrator/SKILL.md) distinguishes ordinary
project assignments, review order and strict wrappers from a configured
campaign pipeline. Local orchestration changes include
strict warnings and stale-import feedback, cached package-aware paths, daemon
checks for changes to local sources, artifacts and root package configuration,
tracking imports across comments between header tokens,
an opt-in package precheck, worker guidance on trusted markers, draft
isolation and joint preparation of shared imports,
conservative worker limits for incomplete or failed reports and support for
a separate read-only dependency snapshot in static and statement checks.
Regression tests include worker recovery and path dependency checks.

- [Upstream repository and revision](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/tree/ad66167fc8997111c3e227a50bdbca622ce69d20)
- [Collection license](LICENSE)
- [Third-party notices](THIRD_PARTY_NOTICES.md)
- [Provenance](PROVENANCE.md)
