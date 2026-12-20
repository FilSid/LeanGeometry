# From a mathematical source to the next proof

**P2.3 discussion draft.** This proposal extends the [active research
workflow](agent-workflow.md#p21-continuous-research-with-two-supporting-modes).
The [milestone rule](../docs/acceptance.md#choosing-milestones) and
[working from prose](../examples/starter/README.md#working-from-a-roadmap)
already apply. The navigation design and candidate filter below remain
proposals. No required form, database or scheduler is introduced.

## Could the roadmap be the research entry point?

Try a short [subject index](README.md#existing-results-and-proposed-work)
with a link to the current mathematical question for each subject. A
reader coming from a paper can reach the same question through its
source tag. Keep the evolving account in one topic, even when several
papers need the result. A topic can start with just a paragraph.

Consider [GMT-stack 14.6.2](gmt-and-mcf.md#first-joint-theorem).

- **For a mathematician**, explain how the [weight calculation](#weight-of-a-smooth-slice)
  contributes to identifying the measure on a time slice. Identifying
  the curvature and proving the transport identity remain separate steps.
- **For a contributor**, start at the same calculation. Check almost
  everywhere measurability of both the position and tangent plane maps
  for the induced area measure. If both are available, apply the marginal
  identity and move on to the next missing input.
- **For a reviewer**, follow the source tag to the requested statement.
  When an independently reviewed proof graph exists, link the relevant
  nodes alongside the Lean declarations and tests. A newly chosen Lean
  proof should leave the historical argument readable.

This design would let a program collect explicit headings, links, source
tags and declaration names. A link to another topic might indicate a
prerequisite, an alternative or context. Only an explicit relation can
support automatic filtering. An ambiguous link requires judgment.
An open question for a trial is whether contributors can locate the
same next obligation from both the subject and the source without
maintaining a second progress table.

## Which dependencies answer the question?

Consider the [Kähler cone example](../papers/Tosatti-KAWA/docs/Checklist.md#L34-L40).
The lecture notes index lists finite dimensionality of the cohomology
space as a prerequisite for openness. That prerequisite is still partial.
The [Lean proof](../papers/Tosatti-KAWA/LeanWorkspace/KAWA/Nef.lean#L19-L41)
uses the real module topology and an open quotient map. A separate result
compares topologies in finite dimension. Across the [local index](../papers/Tosatti-KAWA/docs/progress.tsv)
at [1b10a1c](https://github.com/FilSid/LeanGeometry/commit/1b10a1c46969b0fafa69e7b95d17b615bff53489),
16 of 52 entries marked as proved in the original form have a direct
source prerequisite marked partial or open. Work on the lecture notes
continues. These counts describe coverage of the source. They cannot
establish whether a particular Lean proof is missing an input.

| Question | Evidence | What changes it? |
| --- | --- | --- |
| How does the source argue? | Source passages, direct steps, citations, gaps and alternatives. Open the [lecture browser](../papers/Tosatti-KAWA/docs/Dependencies.html) locally and select `U2.open`. | A revised source or a correction to the reading. |
| How does the implemented proof work? | The actual statement, constants used by its proof, imports and axiom audit at a revision. The [KAWA extractor](../papers/Tosatti-KAWA/checks/edges.txt#L7-L13) reads constant references. | A different proof, interface or dependency revision. |
| What is worth doing next? | The requested scope, roadmap milestones, available results, open work and blockers. | A change of goal, a newly verified result, a failed route or a competing claim. |

If the request concerns openness, check the topology and try the existing
result. If it asks for the original argument, keep the finite-dimensional
step. If it covers the whole section, reuse openness and keep that step
as a separate goal. This comparison uses the existing index and source.
It makes no new acceptance claim for the independent package.

### Who uses Lean dependencies?

For an interface change, maintainers and agents can run
`python3 scripts/check_imports.py LeanGeometry.GMT.Varifold.Basic`.
The [import check](../scripts/check_imports.py) counts downstream modules
and names affected tests. Lake tracks build dependencies for incremental
rebuilds. Importing a module makes results available without implying
that a particular proof uses them.

For a particular theorem, inspect its compiled constant references with
`getUsedConstantsAsSet`. For instance, `weight_apply` directly uses
`Measure.map_apply` in its [proof](../LeanGeometry/GMT/Varifold/Basic.lean#L31-L33).
Use `#print axioms` for the theorem's transitive axioms. The
[library audit](../test/independent/LibraryAxioms.lean) follows references
from all local declarations, including private ones, and reports aggregate
results. Derive this evidence from the revision under review.

### How the source graph could fit

A short roadmap can start before any formal statement exists. For a
complex source proof, the [LeanAFskills graph procedure](../.agents/skills/build-proof-dependency-graph/SKILL.md#phase-0-author-freeze-anchors-before-graph-extraction)
requires exact author-approved declarations and a frozen manifest. Its
reader studies the source independently of the implementation. Keep the
reviewed graph intact. A roadmap milestone could link to one or more
versioned source nodes and their actual Lean clients. Several milestones
can use the same result. Avoid a second manually maintained status list.

In a six-node fixture the target needs a common lemma and one of two
routes. One route has an explicit source gap. The other cites an external
result. The graph checker includes both routes in the root closure and
reports the gap even when the structural review queue is empty.

```text
Target
  requires  Common lemma
  and one   Route A → missing argument in the source
            Route B → cited result to check at the current pin
```

Here arrows point to prerequisites. Keep [joint needs and alternatives](../.agents/skills/build-proof-dependency-graph/SKILL.md#L198-L213)
distinct. A checked source gap still needs mathematics if that route is
chosen. A citation still needs a usable proof. Taking every reachable
leaf as a job would assign both routes and might even assign a standing
assumption. The export can support navigation. Keep edge justifications
and the revision of the underlying source record available for review.

### What could a task selector safely infer?

Tau Ceti has two mechanisms. Its [ordinary instructions](https://github.com/TauCetiProject/TauCetiWorker/blob/fba0044bd65a699c72f35781ee01d09091f5d6cf/prompts/roadmap.md#L3-L16)
ask the worker to trace a missing step to a specific milestone and check
overlap by mathematical content. With an explicit target list the
[assignment code](https://github.com/TauCetiProject/TauCetiWorker/blob/fba0044bd65a699c72f35781ee01d09091f5d6cf/tauceti_worker/work_units.py#L4417-L4442)
applies live status, filters eligible items, checks PRs again and attempts
a claim when configured.

An offline trial used [two real target rows](https://github.com/TauCetiProject/TauCetiRoadmap/blob/408140bf4234f572a49b4f84b1d32c2d8cf43b2f/goals/GRH-items.md#L80-L82),
the pinned worker functions and simulated PR records. The second item
needs the first. With no PR the first was eligible. An open PR on the
first left neither eligible. A [partial merge](https://github.com/TauCetiProject/TauCetiWorker/blob/fba0044bd65a699c72f35781ee01d09091f5d6cf/tauceti_worker/targets.py#L373-L405)
left the first item incomplete and eligible again. A complete merge with
the matching marker made the second eligible.

For a possible read-only filter, consider only prerequisites of the
chosen route. Exclude completed or already claimed work and report why
a dependent task is waiting. Flag unclear inputs for review. The agent
would rank eligible steps by the user's goal and mathematical value.
Selecting a candidate would neither reserve it nor certify its proof.

For a trial on a single working branch, consider a prerequisite usable
once its proof and intended client pass local checks. Recheck ownership
before assigning work. Delivery would still require independent review
and full verification. No selector or claim service is enabled here.

### What Lean Blueprint can tell us

[Lean Blueprint's four flags](https://github.com/PatrickMassot/leanblueprint/blob/56e066d30fb7b608a63f4241fee80982d7eae3ef/leanblueprint/Packages/blueprint.py#L217-L238)
answer different questions about an annotated graph. In an isolated
test of the status logic, a dependency with only its statement marked
complete allowed `can_prove` on a downstream proof. Marking that proof
complete gave `proved` while `fully_proved` stayed false. The latter checks
the node and all its ancestors for proof markers, exempting definitions.
The companion
[declaration check](https://github.com/PatrickMassot/checkdecls/blob/3d425859e73fcfbef85b9638c2a91708ef4a22d4/Main.lean#L17-L26)
only looks up names.

The [research workflow](agent-workflow.md#p23-search-compare-and-prove-the-missing-step)
uses two practical questions. Can a reviewer already
inspect the exact type and the proposed use? Does this proof route have
verified inputs in the current checkout? For the slice below, one agent
can test the general weight identity while another studies measurability
of the actual slice. Until the latter is proved, the specialized application
remains open. A draft stays isolated. Recheck affected clients on interface
changes and use the existing acceptance procedure at delivery. This needs
no Blueprint installation or four-state workflow.

## How much to plan

Start with a goal and an example of what a successful user could do with it.
Sketch the significant results between here and that goal. Detail only the
next milestone and the prerequisites needed to choose the next proof.
Extend the sketch when the proof reveals more. Reuse the existing topic
roadmap and link the source once.

| Input | First decision | Example of a first useful result |
| --- | --- | --- |
| Paper | Pin the edition, corrections and requested claims. Work backwards from the precise conclusions. | An important intermediate proposition under its original assumptions. |
| Book or lecture notes | Identify the concepts and results the reader wants to learn or reuse. Include a worked use of each new interface. | A comparison theorem with a model space where equality holds. |
| Stack or other evolving reference | Pin the revision and stable tags. Follow relevant references and check conventions at each transition. | A local definition and an example distinguishing it from a competing definition. |
| A new research question | Fix the proposed statement. Probe examples and counterexamples before committing to a proof route. | A necessary special case or a counterexample identifying a missing hypothesis. |

Scope matters. If the user asks for a whole chapter, each requested result
stays in scope even if the last theorem never calls it. If the assignment is
one theorem, a cited chapter is a source of candidates. A source passage
that cannot be checked remains an explicit limit on fidelity.

## How to select and split work

1. **Name the consumer.** What exact statement needs this fact? What
   objects and assumptions are needed just to state it? What additional
   facts would a proposed proof use? Keep alternatives separate. If two
   branches both need the same result, give it one owner.
2. **Try the client.** Test the intended type against the pinned checkout.
   Search by the geometric object, then by the underlying operation.
   Check current work and open PRs for overlap when accessible. A remote
   search that failed gives no evidence that the work is unclaimed.
3. **Choose a ready step.** Respect explicit priorities. Follow the next
   unmet milestone back to a missing prerequisite with usable inputs.
   Among comparable steps prefer the one that decides whether the route
   works, then one that unblocks several users. Work on another
   independent step while waiting. Leave an unrelated easy lemma aside.
4. **Split at usable statements.** Give a worker the hypotheses,
   conclusion, available declarations, intended client and files they
   own. Keep the same conventions and witnesses throughout. For example,
   proving ∀ i, ∃ s, P i s does not produce ∃ s, ∀ i, P i s. Pass a common
   subsequence explicitly or keep its construction in one task.
5. **Check before reuse.** Validate the dependency and its client. The
   next proof may use verified intermediate results before the entire
   milestone is accepted. Apply [formal acceptance](../docs/acceptance.md)
   to the delivered claim. Do not infer its parent from a list of passing
   subclaims.

### When new evidence changes the plan

| Evidence | Action |
| --- | --- |
| An existing declaration passes the typed client and axiom check | Cite it, remove the redundant proof task and reconsider its users. |
| A result would work after a change of representation | Prove the needed implication with explicit hypotheses. Test the original client again. |
| A promising declaration occurs only on another revision, or uses an extra axiom | Keep a candidate link. Preserve the current pins and leave the obligation open. |
| A counterexample defeats one route | Keep the counterexample and try a remaining route. A counterexample to the target itself requires a mathematical decision. |
| A declaration or source assumption changes | Rebuild affected clients and revisit comparisons that used that assumption. Keep unrelated work moving. |
| Another contributor has the same task | Coordinate reuse or work on an independent prerequisite. Test the integrated version before relying on it. |

A circular list of needs calls for a closer look at the proof. Separate
the common definition or weaker intermediate statement, or use a different
route. A change of file order alone cannot resolve a mathematical circle.
Revise only the relevant part of the plan. Use the existing
[handoff](agent-workflow.md#p26-leave-a-short-usable-handoff) when the
choice affects the next session.

## Trial on LeanGeometry

### Weight of a smooth slice

Consider the [smooth-to-Brakke milestone](gmt-and-mcf.md#first-joint-theorem).
For one slice with area measure μ, position F and plane map T, the weight
of the joint pushforward should be the position pushforward. Searching for
"varifold" finds a [surface version](../LeanGeometry/Ilmanen1995/SurfaceVarifold.lean#L107-L124)
and a [graph formula](../LeanGeometry/GMT/Varifold/Integral.lean#L56-L62)
that already assumes a rectifiable representation. Neither forces us to
wait for the general area formula.

Unfolding [weight](../LeanGeometry/GMT/Varifold/Basic.lean#L21-L23)
leaves a first marginal. The pinned [Mathlib pair of lemmas](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L1185-L1195)
applies directly. Both clients below passed strict Lean 4.36 checks on the
project pins. Both upstream declarations use only the three standard axioms.

```lean
module

import LeanGeometry.GMT.Varifold.Basic

open LeanGeometry.GMT.Varifold MeasureTheory

variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] {m : ℕ} (μ : Measure A)
    {F : A → E} {T : A → OpenGA.Grassmannian E m}

example (hF : Measurable F) (hT : Measurable T) :
    weight (μ.map (fun x ↦ (F x, T x))) = μ.map F :=
  Measure.fst_map_prodMk hF hT

example (hF : AEMeasurable F μ) (hT : AEMeasurable T μ) :
    weight (μ.map (fun x ↦ (F x, T x))) = μ.map F :=
  Measure.fst_map_prodMk₀ hF hT

#print axioms MeasureTheory.Measure.fst_map_prodMk
#print axioms MeasureTheory.Measure.fst_map_prodMk₀
```

**Decision.** Reuse the first marginal identity. For the actual slice, seek
the weakest sufficient measurability result for the position and plane maps
under the induced area measure. Check whether the available chart results
already supply it. Equality of the induced area with Hausdorff measure on
an embedded image and identification of weak curvature remain separate
obligations. A multiply covered immersion can have the same image with
different weight. The time-dependent transport argument can proceed in
parallel once the shared conventions are fixed.

### A tempting shortcut fails

For [unit blow-up almost everywhere](gmt-and-mcf.md#resuming-the-tangent-plane-problem),
the [half-plane test](../test/LeanGeometryTests/TangentConeCompat.lean)
rules out a pointwise converse from the cone condition alone. It leaves
the almost-everywhere goal open. Try the small-remainder transfer lemma
while separately checking the chart estimate it needs. A measurable
choice of planes requires its own argument. The [Tau Ceti GMT plan](https://github.com/TauCetiProject/TauCetiRoadmap/blob/408140bf4234f572a49b4f84b1d32c2d8cf43b2f/TauCetiRoadmap/GeometricMeasureTheory/README.md#L286-L329)
provides useful targets. An item in that plan does not prove the required
statement at our pin.

## What the other projects actually automate

- **Tau Ceti.** [RoadmapWorker](https://github.com/TauCetiProject/TauCetiRoadmapWorker/blob/433b302a2b3b3519a6069541c883f1d438b9b56a/README.md#L3-L13)
  accepts a human target. Its [design instructions](https://github.com/TauCetiProject/TauCetiRoadmapWorker/blob/433b302a2b3b3519a6069541c883f1d438b9b56a/prompts/design.md#L51-L82)
  trace needed facts back to declarations, other targets or gaps. A
  [validator](https://github.com/TauCetiProject/TauCetiRoadmapWorker/blob/433b302a2b3b3519a6069541c883f1d438b9b56a/tauceti_roadmap_worker/lanes/design.py#L25-L84)
  checks the records. The [board](https://github.com/TauCetiProject/TauCetiRoadmapWorker/blob/433b302a2b3b3519a6069541c883f1d438b9b56a/tauceti_roadmap_worker/board.py#L431-L467)
  dispatches review and repairs. Separately, the [goal generator](https://github.com/TauCetiProject/TauCetiRoadmap/blob/408140bf4234f572a49b4f84b1d32c2d8cf43b2f/.github/scripts/gen_goals.py#L189-L205)
  holds ambiguous routes and unresolved dependencies. The proof worker's
  [optional list](https://github.com/TauCetiProject/TauCetiWorker/blob/fba0044bd65a699c72f35781ee01d09091f5d6cf/tauceti_worker/targets.py#L594-L658)
  filters by completed prerequisites and can shuffle eligible areas. This
  leaves mathematical priority to the research process. A separate
  [progress audit](https://github.com/TauCetiProject/TauCetiProgress/blob/ca96df8f0651b9bfe96f88ce845e517cf16646e0/progress/audit.py#L984-L1008)
  rejects confirmations relying on missing or admitted declarations.
- **LeanAutoformalizationSkills.** The [graph skill](../.agents/skills/build-proof-dependency-graph/SKILL.md)
  describes a source proof after approval of its anchors. The
  [parser](../.agents/skills/build-proof-dependency-graph/scripts/proof_depgraph.py#L940-L957)
  deliberately omits Lean completion from its graph export. Changing a
  leaf's Lean status in a two-node trial left the exported topology
  unchanged. Use [proof assignments](../.agents/skills/lean-orchestrator/references/packets.md#L7-L71)
  for implementation. Validate availability against the checkout.
- **DeepMind Formal Papers and PaperLib.** The [TeX outliner](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/scripts/tex_outline.py#L1086-L1105)
  records locations, adjacent proofs and at most five references from a
  statement body. Treat these as leads. The [search tool](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/scripts/search_paper_lib.py#L16-L34)
  supports types, carriers and reverse dependencies. Its [overlap check](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/scripts/open_claims.py#L315-L343)
  relies on a snapshot. The [reverse import walk](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/scripts/reverse_cone_ci.py#L405-L439)
  chooses checks. In a [worked paper](https://github.com/google-deepmind/formal-papers-2024/blob/ddfd8d4fc6153b3db68d4d48a269a10cba85e6a3/arxiv/2407.14091/Papers/arxiv_2407_14091/SpectralInequalities.lean#L248-L263),
  two general [PaperLib results](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/SetFamily/JohnsonIncidence.lean#L310-L348)
  support a specialized inequality. The process and paper links refer
  to separate revisions. Neither changes our dependencies.

## First handoff trial

Two fresh agents were given the questions without this draft. One recovered
both first marginal lemmas and checked the clients. The other rejected the
cone shortcut, selected the transfer lemma and identified the shared
subsequence still needed in the [Ilmanen example](README.md#ilmanen-milestones).
This tests whether the project guidance supports those decisions. It
does not measure a speedup. For the next trial compare time to the same
independently accepted result, including rework.
