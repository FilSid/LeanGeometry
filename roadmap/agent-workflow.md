# Building geometric knowledge with agents

[Research roadmap](README.md) · [Starter prompts](../examples/starter/README.md#working-with-an-agent) · [Project instructions](../AGENTS.md)

The three working modes and short topic handoffs are in use. The rest of
P2.2–P2.6 is a proposal for discussion. The knowledge map check is an
optional tool. Existing proof, review and pre-commit requirements still apply.

## P2.1 Choose a mode by the intended result

| Request | Mode | When to move on |
| --- | --- | --- |
| Build a theory from notes or formalize a major theorem | Continuous research | Work through the dependencies of a testable milestone. At the milestone, switch to acceptance. |
| Repair an import, fill a small gap or add a regression test | Routine development | Check the change and its direct users. Return to the parent goal if there is one. |
| Review a key theorem, a milestone or a PR | Formal acceptance | Report the exact scope verified. Return unresolved claims to research. |

Continuous research is the default for ongoing work anywhere in geometry.
The unit of progress is a mathematical result a reader can use. For a
textbook topic, start with a definition and an example or theorem that
needs it. For a major theorem, start with its precise conclusion and work
backwards. A standalone contribution can start without a roadmap entry.

During research, check a changed file against up-to-date dependencies,
then build the affected target and test its users as the interface settles.
Keep the cache. Work on independent steps while longer checks run. A failed
prerequisite blocks the results that rely on it. If the goal cannot be
reached within scope, hand off the best proved result and the exact gap.

### Why acceptance has a separate mode

A researcher can make progress while the main theorem is open. For example,
the [unit component limits](../LeanGeometry/Ilmanen1995/GaussianUnitComponents.lean)
are useful even though Theorem 1 still needs a common subsequence and
global assembly. During research, pursue the next missing step. During
acceptance, fix the revision and decide which claim a reader can rely on.
Here the component result can pass while Theorem 1 stays open.

Acceptance can also be a standalone review of someone else's PR. The
reviewer can return evidence or a precise objection without editing the
proof. Identify a mismatch, the smallest failing example or the missing
check and send it back for repair. An acceptance request alone carries no
merge authority.

A local lemma can go directly from development to a focused client test.
Do the relevant acceptance work once for the milestone or PR. A key source
statement still needs early review before a long proof effort. If its
meaning changes, revisit that review.

## P2.2 Keep project rules short and load procedures on demand

Keep modes, mathematical standards, package boundaries and required checks
in [AGENTS.md](../AGENTS.md). Use the [skill index](../.agents/INDEX.md)
at the point of need. A small repair might use only search or elaboration.
For a major source theorem, use statement audit early. Add a source
dependency graph when competing proof routes or shared prerequisites make
it useful. Load orchestration when several contributors need coordination.

Place each decision where a contributor will use it.

| Question | Where the answer belongs |
| --- | --- |
| What applies on every task? | Project instructions give the proof standards, allowed scope, draft boundary and handoff rule. |
| Which procedure helps now? | The skill index routes to an existing skill. For Scott's [frozen declaration procedure](../.agents/skills/lean-orchestrator/SKILL.md), flag the draft exception at selection. Placeholder proofs stay outside the library and its imports. |
| What can a program decide? | Check import boundaries, visible names, tests and transitive axioms from the actual checkout. Link to the result. |
| What needs mathematical judgment? | Authors and reviewers use the same criteria for fidelity, useful generality and reuse. The reviewer checks the evidence independently. |

[Tau Ceti's agent instructions](https://github.com/TauCetiProject/TauCeti/blob/29f3df25f8ea30b06c34d3f8eeb97136f1b83b55/AGENTS.md#L1-L21)
separate project rules from the [worker prompt](https://github.com/TauCetiProject/TauCetiWorker/blob/0a537b46fbb44056370a0534cfc8ecfa13920c15/prompts/roadmap.md#L16-L25)
and review rubrics. A useful [test for extra hypotheses](https://github.com/TauCetiProject/TauCeti/blob/29f3df25f8ea30b06c34d3f8eeb97136f1b83b55/.github/pull_request_template.md#L44-L55)
is to ask whether the mathematics needs each one. A failed build after
removing it establishes only that this proof used it. Try to derive it,
find a counterexample or record the conditional result. Reviewers who find
duplication should point to a replacement and show how to use it.

### Optional research from a roadmap

This proposed feature would choose the next task within an explicitly
selected roadmap. It would use continuous research and the existing skills.
A roadmap alone would start nothing. Ordinary contributions from papers,
books and lecture notes would remain open without one.

1. Given a selected goal and a work limit, read its current handoff.
   Follow a missing prerequisite back to a step with available inputs.
   Check the pinned code, active tasks and open PRs for overlap.
2. Use `lean-workflow` for routing and `lean-search-discovery` to verify
   reuse. Call `lean-statement-audit` for a key claim. Use
   `build-proof-dependency-graph` for a source whose proof needs it and
   `lean-orchestrator` only for authorized parallel work.
3. Check the resulting proof and its client. Update the handoff with
   evidence. A partial proof leaves its parent open. Move to acceptance at
   the requested milestone. Stop if no justified next step remains, the
   limit is reached or the target needs a mathematical decision.

Try a read-only selection first. For the tangent problem, a good output
would name the small-remainder lemma, the consumer and the half-plane
counterexample. Someone asking for a local repair should see none of this
coordination overhead.

## P2.3 Search, compare and prove the missing step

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

For example, the [path-length exercise](../examples/starter/README.md#continuous-research)
reduces to a pinned Mathlib lemma. The [first variation decomposition](gmt-and-mcf.md#first-variation)
has a candidate in a newer Tau Ceti revision. Only the first is immediately
available. A decision to upgrade dependencies belongs in a separate change.

## P2.4 Coordinate around mathematical statements

One contributor coordinates the interfaces and integrates the work. Give
each parallel task a goal with precise hypotheses, known inputs, a consumer
and disjoint files to edit. Compare the mathematics as well as names and
paths. If two tasks need the same helper, assign it once. If an interface
changes, notify its users and recheck affected proofs before integration.

For [the tangent-plane problem](gmt-and-mcf.md#resuming-the-tangent-plane-problem),
one contributor could prove the small-remainder estimate while another
checks how to get the required estimate on chart pieces from Tau Ceti.
Agree on the ball convention and normalization first. The integrator tests
their composition, updates shared imports and records remaining gaps. An
independent reviewer compares the final statement with the source.

## P2.5 Separate evidence for the statement, proof and integration

| Question | Evidence at the revision under review |
| --- | --- |
| Does the claim express the intended mathematics? | Source comparison, full quantifiers and definitions, a meaningful example for new predicates and independent review for key claims. Check boundary cases and Lean defaults such as a zero integral without integrability. |
| Was it proved under the stated assumptions? | A client exercising the intended type, `assert_no_sorry`, `#print axioms` and a check that no hypothesis hides the conclusion. Keep drafts, conditional results and corrected statements distinct. |
| Does it work in the library? | Affected clients, required build and tests, [library-wide audit](../test/independent/LibraryAxioms.lean) and separate evidence for any affected independent package. |

Link the evidence in the [PR template](../.github/PULL_REQUEST_TEMPLATE.md).
When a statement, dependency or source changes, identify the affected claims
and refresh their evidence. Record checks that were skipped or interrupted.
A passing test on one package leaves other packages unverified.

## P2.6 Leave a short, usable handoff

Keep one current handoff on the topic roadmap. Replace it when the next
step changes. Answer five questions in a few lines. What is the goal and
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

Three practices help keep the records small.

- [Mathlib checks indexed names](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/scripts/check-yaml.lean#L27-L55)
  in a compiled environment. Our [optional check](../scripts/check_knowledge_map.py)
  tests the local topic table with each advertised import in isolation.
- [Lean Blueprint](https://github.com/PatrickMassot/leanblueprint/blob/56e066d30fb7b608a63f4241fee80982d7eae3ef/README.md#L128-L193)
  distinguishes prerequisites needed to state a theorem from those used by
  its proof. Capture that distinction when alternative proofs are possible.
- [PFR's source table](https://github.com/teorth/pfr/blob/f494b1178185ae80757f60a08276e1b2fbdbc66f/formalization.yaml#L298-L383)
  records differences from the original result. Keep corrections such as
  [Ilmanen Theorem 3](../papers/Ilmanen1995/README.md) with the source claim.
  Use the knowledge map to locate the result and link to the correction.

## Measuring the 100× goal

See the [proof editing experiment and deployment assessment](../docs/agent-feedback.md)
for repeated edits, first loads and the difference between diagnostics
and acceptance.

Compare the time to the same accepted mathematical outcome under the same
review standard. Include failed attempts and rework. Track waiting for
verification separately from time spent rediscovering work, coordinating
and proving new mathematics. Count overlapping waits only once. Report
total agent time alongside elapsed time when using parallel workers.

Start with a local repair, a topic handoff and a theorem review. Use
comparable tasks, the same hardware and dependency pins, and separate cold
and warm runs. Record the median and range across repetitions. For a handoff,
check whether a fresh contributor finds the usable theorem, the rejected
route and the next proof obligation without help.

A 100× reduction in elapsed time requires removing 99% of the baseline
time. If verification accounts for half of it, eliminating all verification
waits could at most double throughput at fixed resources. Compare full
acceptance with full acceptance and local feedback with local feedback.

### First local observations

At [5d58514](https://github.com/FilSid/LeanGeometry/commit/5d58514a86dbfcc08eda4eb906f0dc36d5e5fd1f)
with Lean 4.36.0 and warm dependencies, we ran
`lake env lean -DautoImplicit=false -DwarningAsError=true <file>`
three times per unchanged file in the same workspace.

| File | Median | Range |
| --- | --- | --- |
| [Starter example](../examples/starter/GeometryStarter.lean) | 4.05 s | 3.90–6.36 s |
| [Tangent-plane client](../test/LeanGeometryTests/TangentConeCompat.lean) | 4.53 s | 4.28–5.52 s |

These runs measure local feedback only. The next experiment should include
an actual edit, affected clients and rework through acceptance. A first
handoff trial found the half-plane obstruction and the next lemma from
the roadmap without the original conversation. It also exposed the need to
separate almost-everywhere existence from measurable choice.

## Sources for the proposal

- **Scott Armstrong.** [Proof tasks and handoffs](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/blob/ad66167fc8997111c3e227a50bdbca622ce69d20/skills/lean-orchestrator/references/packets.md#L7-L59)
  give each worker a bounded problem. The [build pipeline](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/blob/ad66167fc8997111c3e227a50bdbca622ce69d20/skills/lean-orchestrator/references/build-and-landing-pipeline.md#L289-L365)
  needs separate setup. Our [CI](../.github/workflows/lean.yml) checks the
  skill collection. It does not deploy a scheduler or a shared compiler.
- **DeepMind Formal Papers and PaperLib.** [Search and separation of reusable results](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/AGENTS.md#L13-L30)
  support handing off a standalone mathematical statement. A [worked source index](https://github.com/google-deepmind/formal-papers-2024/blob/ddfd8d4fc6153b3db68d4d48a269a10cba85e6a3/arxiv/2407.14091/README.md#L55-L81)
  connects one paper to both shared and paper-specific proofs. The
  [overlap check](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/scripts/pre_commit.py#L1899-L1921)
  warns about paths in a snapshot of open PRs. It cannot reserve a theorem.
  The
  [formalization skill](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/.agents/skills/formalize/SKILL.md#L39-L64)
  checks for vacuous hypotheses and default values. The [annotation validator](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/scripts/check_annotations.py#L16-L25)
  checks references and declaration locations. Mathematical agreement still
  needs review.
- **Tau Ceti.** The [worker prompt](https://github.com/TauCetiProject/TauCetiWorker/blob/0a537b46fbb44056370a0534cfc8ecfa13920c15/prompts/roadmap.md#L3-L26)
  connects prerequisites to a milestone. Its optional [target selection](https://github.com/TauCetiProject/TauCetiWorker/blob/0a537b46fbb44056370a0534cfc8ecfa13920c15/tauceti_worker/targets.py#L470-L477)
  requires completed prerequisites and [excludes partial work](https://github.com/TauCetiProject/TauCetiWorker/blob/0a537b46fbb44056370a0534cfc8ecfa13920c15/tauceti_worker/targets.py#L253-L280)
  from completion. The [review rubric](https://github.com/TauCetiProject/TauCetiReview/blob/eeddcfde3c314377cd57a589244165f45d5cb51e/rubrics/reuse.md#L8-L39)
  asks reviewers to find actual substitutes for duplicated work. The
  [progress instructions](https://github.com/TauCetiProject/TauCetiProgress/blob/07b1a6ba97fc8d6b21094c6f9e21d654b6b5cd9c/progress/prompts/status.md#L14-L26)
  call for checking historical gaps against current code.
