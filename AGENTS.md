# Working in LeanGeometry

## Working modes

Start with [geometry-research](.agents/skills/geometry-research/SKILL.md) for
formalization in this checkout or a fork. Use the existing checkout unless
the user requests a worktree. Respect planning-only and read-only requests.

For an intended [contribution](CONTRIBUTING.md), start with one reviewable
claim, its source and a client. Check the expected evidence before scaling
up. Keep unrelated work separate. Use the local contribution checker before
opening a PR. Preparing a contribution does not authorize publishing it.

Use one lead agent by default. Start parallel agents only when the user
requests them. Follow the [parallel workflow](roadmap/agent-workflow.md#p24-coordinate-around-mathematical-statements)
for team size, compilation and integration. Independent review can take
place later. Never certify your own work.

- **Continuous research** is the default across geometry. From a goal, paper,
  book, notes or Stack entry, reuse or make a short [roadmap](roadmap/README.md)
  in plain language. Respect the requested milestones and order. Choose
  the next necessary step with verified inputs and continue within scope.
  Stop at the requested goal or limit, a decision requiring the researcher
  or an evidenced impasse. Continue independent work within the agreed order
  while a dependency is blocked.
- Invoke **routine development** for focused repairs, lemmas and tests.
  It also works alone without a roadmap.
- Invoke **formal acceptance** at every delivered formalization milestone
  or assigned result, including standalone work. Check for independent
  review and automatically return the [certificate or pending report](docs/acceptance.md).
  This also supports standalone PR review. Neither review nor research
  authorizes a merge.

Every PR to `main` needs a [PR certificate](docs/acceptance.md#before-merging-into-main),
including maintainer and fork contributions. The lead prepares the
current head's evidence. CI records verification. The maintainer checks
independent review and scope before merging.

Keep one [short handoff](roadmap/agent-workflow.md#p26-leave-a-short-usable-handoff)
per active topic. At a milestone, blocker or transfer, update only what changed.
Link to existing evidence. Avoid per-lemma reports.

## Naming and migration

- Before adding, extracting or moving Lean code, apply the [naming rules](docs/architecture.md#naming) and [Lean naming skill](.agents/skills/lean-naming-style/SKILL.md). Search the pinned dependencies and nearby declarations. Choose the mathematical subject, the narrowest useful import, the object namespace and the conclusion-based name. Put source numbers in the index.
- Use UpperCamelCase module paths. Follow Mathlib for declarations. Keep established mathematical names such as Brakke. Avoid author codes and proof-stage suffixes for new reusable results. Apply this incrementally and preserve existing imports and fully qualified names.
- Before handing off, run `python3 scripts/check_imports.py`. Review each new public name from a client's perspective and check the source index. For extraction, test old and new imports separately. For Ilmanen, follow the [three migration phases and stopping criteria](roadmap/README.md#gradual-ilmanen-migration).

## Mathematical generality

Generalize when justified by the mathematical source, the proof itself, or a concrete application. Prefer parameterized definitions when specialization recovers the intended statement with its original hypotheses.

Keep mathematically distinct notions separate and prove their relationships under explicit assumptions.

When further generalization requires substantial new mathematics unrelated to the current goal, complete the current result first and record the possible extension for future work.

## Library and sources

- Run Lake at the root. Use `module`, the `LeanGeometry` namespace, `public import`
  for public dependencies and `import` for proof tools. Follow the
  [subject layout](docs/architecture.md). Search pinned Mathlib, compatible
  upstream results and local modules before proving a missing step. Put
  reusable results under their natural subject. Keep proof details private.
  Keep drafts, placeholders and separate research packages outside the
  main library and its imports.
- Record the source version, precise location, corrections and status in
  the source index. Use the [shared review criteria](docs/acceptance.md)
  from the start. Before freezing a key source theorem, obtain independent
  review of its full statement and definitions and author confirmation.
  Link the review and revision. Explain changes and recheck affected results.
- Keep the toolchain, Lake configuration and manifest pinned. Propose upgrades
  separately with motivation, versions, affected results and checks. For a
  first build see `scripts/prepare_paperlib_checkout.py`. Use
  `lake exe mathlib/cache get` for the Mathlib cache.
- Preserve the [skill collection and attribution](.agents/UPSTREAM.md).
  Check updates with `python3 .agents/scripts/verify_repository.py`.

## Verification

- Use [strict local feedback](docs/agent-feedback.md) while editing. Before
  relying on a change, rebuild affected targets and check clients. Test new
  public results at the intended type with `assert_no_sorry` under
  `test/LeanGeometryTests/` and register in `test/LeanGeometryTests.lean`.
  Keep root compatibility tests separate.
- Before committing run `lake build --wfail` and `lake test --wfail`.
  Audit all modules, including private declarations, with
  `lake env lean -DwarningAsError=true --run test/independent/LibraryAxioms.lean`.
  Record `#print axioms` for delivered results. Only `propext`,
  `Classical.choice` and `Quot.sound` are standard. Keep `sorryAx` in drafts.
  Disclose any other axiom for review. It blocks a clean certificate.
- For research PRs update [research progress](docs/research-progress.md)
  with links to the source, declarations, supporting results, review,
  proof status, checks, deviations, remaining gaps and next step.
