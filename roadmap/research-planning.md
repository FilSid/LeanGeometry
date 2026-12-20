# From a mathematical source to the next proof

**P2.3 discussion draft.** This proposal extends the [active research
workflow](agent-workflow.md#p21-continuous-research-with-two-supporting-modes).
The [milestone rule](../docs/acceptance.md#choosing-milestones) already
applies. The examples here explore how to select and revise tasks. They
introduce no required form, database, scheduler or new mathematical result.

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
- **Lean Blueprint, PFR and Carleson.** [Lean Blueprint](https://github.com/PatrickMassot/leanblueprint/blob/56e066d30fb7b608a63f4241fee80982d7eae3ef/leanblueprint/Packages/blueprint.py#L217-L238)
  derives statement and proof readiness separately from annotations.
  [PFR](https://github.com/teorth/pfr/blob/f494b1178185ae80757f60a08276e1b2fbdbc66f/PFR/WeakPFR.lean#L1052-L1079)
  uses a conversion from sumsets to difference sets and tracks the changed
  constants. Carleson records an [independent route](https://github.com/fpvandoorn/carleson/blob/1424949aa8a324f12a35c8a8540bcdd4adae1fce/Carleson/Classical/ClassicalCarleson.lean#L120-L145)
  and a [route via a stronger theorem](https://github.com/fpvandoorn/carleson/blob/1424949aa8a324f12a35c8a8540bcdd4adae1fce/Carleson/Classical/CarlesonHunt.lean#L161-L170).
  Matching conclusions tell us which theorem to inspect. The actual
  dependencies determine which proof we may use.

## First handoff trial

Two fresh agents were given the questions without this draft. One recovered
both first marginal lemmas and checked the clients. The other rejected the
cone shortcut, selected the transfer lemma and identified the shared
subsequence still needed in the [Ilmanen example](README.md#ilmanen-milestones).
This tests whether the project guidance supports those decisions. It
does not measure a speedup. For the next trial compare time to the same
independently accepted result, including rework.
