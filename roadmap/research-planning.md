# From a mathematical source to the next proof

[Choosing the next step](agent-workflow.md#choosing-the-next-proof-step) · [Research roadmap](README.md)

## How much to plan

A [plain-language goal](../examples/starter/README.md#working-from-a-roadmap)
can guide the whole project. These are examples of possible starting points.

| Goal | A useful first test |
| --- | --- |
| A paper | Apply a key proposition under its original assumptions, including errata. |
| A textbook chapter | Specialize a comparison theorem to a model where equality holds. |
| Lecture notes | Prove a step left implicit under the lecturer's assumptions. |
| A Stack entry | Compare the definitions behind two citations at the cited revision. |
| A conjecture | Try a special case that could expose a missing hypothesis. |
| A theory | Calculate the weight of a plane using the proposed varifold definition. |

A chapter's statement index can specify the requested coverage. A theorem
already supplied by a dependency can count toward it. For example,
[restricting spatial weight](../docs/knowledge-map.md#varifold-restriction)
follows from Mathlib. Geometric conclusions about the restricted measure
still need their own justification.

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

The [import check](../docs/architecture.md#import-checks-and-verification)
identifies affected clients. A compiled declaration's `getUsedConstantsAsSet`
identifies direct references. For instance, [`weight_apply`](../LeanGeometry/GMT/Varifold/Basic.lean#L31-L33)
uses `Measure.map_apply`. The transitive axiom set answers a different question.

### Optional source graphs and proof views

A complex source proof may benefit from the [LeanAFskills graph](../.agents/skills/build-proof-dependency-graph/SKILL.md#phase-0-author-freeze-anchors-before-graph-extraction).
Extraction requires author-approved frozen statements and a manifest.
Keep the independent source reading, alternatives and gaps separate from
the Lean evidence. Link reviewed nodes by revision and ID where useful.

The [disappearing plane](../examples/proof-view/README.md) exercises this
design with real theorems. Search the source notes, compare the available
declarations and inspect separate lists of constants in types and proof
terms. The selected Lean proof calls a general mass-drop result. Its source
argues by time intervals. The page keeps the difference in generality visible.
The optional export link preserves AND/OR edges and gaps from LeanAFskills.
There is no approved frozen graph for this example. A linked
[certificate](../docs/acceptance.md#reading-a-certificate-alongside-a-proof)
speaks only for the claim it names.

Try reading [14.6.2](gmt-and-mcf.md#first-joint-theorem) this way. The
following links identify obligations in the [local definition](../LeanGeometry/MeanCurvatureFlow/Brakke/Basic.lean#L40-L74).
This comparison is provisional. It has not undergone source graph review.

| What the source uses | Where to look in Lean | What needs checking |
| --- | --- | --- |
| Multiplicity one and the first variation of each slice | `WithCurvature.slices` | The [first marginal](#weight-of-a-smooth-slice) covers only the weight component, conditionally. Integrality and normal curvature require separate arguments. |
| Compactness bounds | `WithCurvature.mass` and `.energy` | The mass bound must hold at every time in the slab. The energy bound concerns a spacetime integral. |
| Integrate transport with equality | `WithCurvature.test` uses `SatisfiesInequality` | Its final relation is `≤`. Prove equality for each admissible test and interval with the same curvature witness, then recover the inequality. |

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

### Lessons from other projects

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

- [Tau Ceti's planner](https://github.com/TauCetiProject/TauCetiRoadmapWorker/blob/d8b1cdc02d1394cd4635bb118808bf2c9c8fa958/prompts/design.md#L56-L82)
  works backwards to pinned results or explicit gaps. Its
  [worker](https://github.com/TauCetiProject/TauCetiWorker/blob/81e473cd098ef62a6adb7c579857e58d40ad26b2/prompts/roadmap.md#L3-L16)
  follows shared prerequisites and compares work by content. Its
  [search memory](https://github.com/TauCetiProject/TauCetiWorker/blob/81e473cd098ef62a6adb7c579857e58d40ad26b2/tauceti_worker/targets.py#L469-L476)
  depends on the target fingerprint and source. Here, revisit a failed
  search when the assumptions, representation, pin or available sources
  change. A failed search does not establish nonexistence.
- [Formal Papers](https://github.com/google-deepmind/formal-papers/blob/7f25530861ff70bbdf0eaaf1e2710275dd63c378/CONTRIBUTING.md#L116-L123)
  checks the scope of the compiled document, prior results and actual
  declarations. Use this to distinguish a request for the last theorem
  from one for every result in a chapter. [LeanAFskills](../.agents/skills/lean-orchestrator/references/packets.md#L22-L33)
  compares assignments with queued and active work before dispatch.
- [Verso Blueprint](https://github.com/leanprover/verso-blueprint/blob/a50858e2aea28aa720bcaae0426e06d3f75ef3c1/src/VersoBlueprint/Realizations/Frontier.lean#L12-L41)
  separates ready statement, implementation and proof work. It
  [checks prerequisite completion](https://github.com/leanprover/verso-blueprint/blob/a50858e2aea28aa720bcaae0426e06d3f75ef3c1/src/VersoBlueprint/Realizations/Frontier.lean#L62-L74)
  and [separates type and body references](https://github.com/leanprover/verso-blueprint/blob/a50858e2aea28aa720bcaae0426e06d3f75ef3c1/src/VersoBlueprint/DependencyAnalysis/Core.lean#L122-L165).
  [FLT](https://github.com/ImperialCollegeLondon/FLT/blob/c507a322670425d83dfe50d92647a4a3a6e35812/blueprint-verso/README.md#L54-L72)
  can show informal steps with no linked declarations. Keep such steps
  visible. The inspected Verso revision [uses Lean 4.37.1](https://github.com/leanprover/verso-blueprint/blob/a50858e2aea28aa720bcaae0426e06d3f75ef3c1/lean-toolchain).
  This trial uses Lean 4.36.0 without adding a package.

**Eligibility trial.** We ran Tau Ceti's
[eligible_items](https://github.com/TauCetiProject/TauCetiWorker/blob/81e473cd098ef62a6adb7c579857e58d40ad26b2/tauceti_worker/targets.py#L756-L763)
in isolation with its target classes. The seven inputs below are simulations,
not status reports. Start with position measurability verified. The slice
application needs position and plane measurability. Rectifiability needs a
chart cover on this route.

| Input | Eligible work |
| --- | --- |
| Plane map and cover open | Plane map, cover |
| Plane map in flight | Cover |
| Plane map partially proved and still open | Plane map, cover |
| Plane map verified | Slice application, cover |
| Alternative A done, B open, both listed as required | B only, target incorrectly held |
| Only A required, B still in the list | B and target |
| Only A required, unused B outside the scope | Target only |

The selector correctly implements conjunction. Getting useful candidates
also requires choosing a route **and** restricting the work to its needs.
If the assignment includes B independently, it must remain in scope.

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

For instance, the general weight formula below can be tested before
measurability of the actual plane map is known. The [fixed-time example](#fixed-time-slice)
supplies that input. Neither a graph nor a task selector is needed here.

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

#### Fixed-time slice

This **standalone experiment** uses the actual position and area measure
of `GeneralSmoothFlow`. The first lemma works with any almost everywhere
measurable plane field. The second constructs one from the spatial
differential at any time in the domain, including endpoints. Each
differential is injective by immersion. The [pinned bundle theorem](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Topology/VectorBundle/Complement.lean#L55-L63)
gives continuous orthogonal projections, which give a continuous plane
field in the OpenGA metric.

Save this block outside the library as `Slice.lean`. From the project
root, build the extra imports on demand and check the file at its path.

```sh
lake build --wfail +TauCeti.Geometry.Manifold.MFDeriv.NormedSpace \
  +TauCeti.Geometry.Manifold.MFDeriv.IsInvertible +TauCeti.Geometry.Manifold.MFDeriv.Basic \
  +TauCeti.Topology.VectorBundle.Complement +Mathlib.Geometry.Manifold.ContMDiffMFDeriv \
  +LeanGeometry.MeanCurvatureFlow.Material +LeanGeometry.GMT.Varifold.Basic
lake env lean -DautoImplicit=false -DwarningAsError=true /path/to/Slice.lean
```

```lean
module

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Topology.VectorBundle.Complement
import LeanGeometry.MeanCurvatureFlow.Material
import LeanGeometry.GMT.Varifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.MFDeriv.Basic

open LeanGeometry.GMT.MeanCurvatureFlow LeanGeometry.GMT.Varifold MeasureTheory
open scoped Manifold ContDiff

local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace V(n) P]
  [IsManifold 𝓘(ℝ, V(n)) ∞ P] [CompactSpace P] [MeasurableSpace P] [BorelSpace P]
  {I : Set ℝ} (A : GeneralSmoothFlow n P I) {t : ℝ} (ht : t ∈ I)
  {T : P → OpenGA.Grassmannian V(n+1) n}

include ht in
theorem weight_map_position_of_aemeasurable (hT : AEMeasurable T (A.inducedArea t)) :
    weight ((A.inducedArea t).map (fun p ↦ (A.position (t, p), T p))) =
      (A.inducedArea t).map (fun p ↦ A.position (t, p)) := by
  have hc : Continuous (fun p ↦ A.position (t, p)) :=
    A.smooth_position.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨ht, Set.mem_univ _⟩)
  exact Measure.fst_map_prodMk₀ hc.measurable.aemeasurable hT

#print axioms weight_map_position_of_aemeasurable

include ht in
theorem exists_continuous_slice_plane :
    ∃ T : P → OpenGA.Grassmannian V(n+1) n, Continuous T ∧
      (∀ p, (T p).plane = (mvfderiv 𝓘(ℝ, V(n)) (fun q ↦ A.position (t, q)) p).range) ∧
      weight ((A.inducedArea t).map (fun p ↦ (A.position (t, p), T p))) =
        (A.inducedArea t).map (fun p ↦ A.position (t, p)) := by
  let F := fun p ↦ A.position (t, p)
  let j := mvfderiv 𝓘(ℝ, V(n)) F
  have hi : ∀ p, Function.Injective (j p) := fun p ↦
    TauCeti.injective_mvfderiv_iff.mpr ((A.immersion t ht).mfderiv_injective (by simp) p)
  have hj : Continuous (fun v : TangentBundle 𝓘(ℝ, V(n)) P ↦ j v.1 v.2) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V(n+1))).continuous.snd.comp
      ((A.immersion t ht).contMDiff.continuous_tangentMap (by simp))
  let T : P → OpenGA.Grassmannian V(n+1) n := fun p ↦
    ⟨(j p).range, (LinearMap.finrank_range_of_inj (f := (j p).toLinearMap) (hi p)).trans
      ((VectorBundle.finrank_eq ℝ V(n) (TangentSpace 𝓘(ℝ, V(n)) (M := P)) p).trans
        finrank_euclideanSpace_fin)⟩
  have hc : Continuous T := by
    apply OpenGA.Grassmannian.isometry_projection.isEmbedding.isInducing.continuous_iff.mpr
    exact TauCeti.continuous_bundle_range_starProjection (F := V(n)) j hj hi
  exact ⟨T, hc, fun _ ↦ rfl, weight_map_position_of_aemeasurable A ht hc.measurable.aemeasurable⟩

#print axioms exists_continuous_slice_plane

open LeanGeometry.Huisken1990
include ht in
omit [CompactSpace P] [BorelSpace P] in
theorem slice_plane_eq_chart_range
    (B : SmoothMaterialCover n P) (i : Fin B.count) (x : Fin n → ℝ)
    (hT : ∀ p, (T p).plane = (mvfderiv 𝓘(ℝ, V(n)) (fun q ↦ A.position (t, q)) p).range) :
    (T (B.coords.chart i x)).plane =
      (fderiv ℝ ((fun p ↦ A.position (t, p)) ∘ B.coords.chart i) x).range := by
  obtain ⟨u, hl, hu⟩ := B.smooth_inverse i
  have hg := (hu.contMDiffAt ((B.open_chart i).isOpen_range.mem_nhds
    (Set.mem_range_self x))).mdifferentiableAt (by simp)
  have hf := (B.smooth_chart i).mdifferentiable (by simp) x
  have hi := TauCeti.mfderiv_injective_of_leftInverse hg hf hl
  have hs := (TauCeti.isInvertible_mfderiv_of_injective (by simp) hi).surjective
  have hc := mvfderiv_comp x ((A.immersion t ht).contMDiff.mdifferentiable (by simp) _) hf
  rw [mvfderiv_eq_fderiv] at hc
  rw [hT]
  have hr := congrArg (fun L ↦ L.range) hc
  let F := fun p ↦ A.position (t,p)
  let c := B.coords.chart i
  let S := mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, V(n)) c x
  let U := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap
  have h₁ := LinearMap.range_comp_of_range_eq_top (mvfderiv 𝓘(ℝ, V(n)) F (c x)).toLinearMap
    ((LinearMap.range_eq_top (f := S.toLinearMap)).mpr hs)
  have h₂ := LinearMap.range_comp_of_range_eq_top (fderiv ℝ (F ∘ c) x).toLinearMap
    ((LinearMap.range_eq_top (f := U.toLinearMap)).mpr
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).surjective)
  exact h₁.symm.trans (hr.symm.trans h₂)

#print axioms slice_plane_eq_chart_range
```

The first lemma's [direct references](#which-dependencies-answer-the-question)
include `GeneralSmoothFlow.smooth_position` and `Measure.fst_map_prodMk₀`.
The import also provides `Measure.fst_map_prodMk`. It does not occur
directly in this proof.

The third lemma checks the same plane in every material chart. A
[smooth inverse](../LeanGeometry/Geometry/Submanifold/MaterialCover.lean#L23-L30)
gives [injectivity](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/Manifold/MFDeriv/Basic.lean#L74-L80)
and [equal dimensions](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/Manifold/MFDeriv/IsInvertible.lean#L61-L67)
give surjectivity of the chart differential. After the chain rule,
[remove a surjective factor](../docs/knowledge-map.md#移动子空间的正交投影)
on each side, including the linear equivalence from the model tangent space.
All three checks used only standard axioms on Lean 4.36. A multiple covering
still passes. See [what remains in M1](gmt-and-mcf.md#first-joint-theorem).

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

## P2.6 What should survive a change of session?

The test for the [P2.6 workflow](agent-workflow.md#p26-leave-a-short-usable-handoff)
is whether a fresh session can identify and check the next step without
the previous chat. An old handoff can point to the right problem even
when its status is out of date.

**Remember why a route stopped.** Keep the narrowest conclusion the
evidence supports and the change that could make a retry useful.

| Observation | Next decision |
| --- | --- |
| The [half-plane edge](#a-tempting-shortcut-fails) refutes a pointwise implication. | Change the hypotheses or seek an almost-everywhere statement. A new compiler cannot fix a counterexample. |
| A chart lemma requires an open time set. | Check the [slice immersion](../LeanGeometry/MeanCurvatureFlow/Basic.lean#L27-L31) at the actual time before imposing that restriction. |
| A proof works assuming an unproved input. | Keep the conditional result and point to its missing premise. Resume the application when the premise is available under the intended hypotheses. |
| A search in a particular revision found no match. | Revisit when the mathematical formulation, search terms, relevant upstream work or available imports change. |
| A module exists at the pin but lacks a local build product. | [Restore that import](../docs/agent-feedback.md#recovering-a-cached-import) and rerun the client. Drop the transient error once resolved. |

**Worked recovery.** A fresh session found the bundle projection theorem
in the existing pin. The next one identified the chart differential as the
missing step. The [slice experiment](#fixed-time-slice) now checks both, so
the [handoff](gmt-and-mcf.md#first-joint-theorem) moves on to rectifiability.

### P2.6.7 Interrupted work

The [recovery procedure](agent-workflow.md#p267-recover-interrupted-work)
assumes the previous author may never have had a final turn.

In an isolated exercise the topic note still asked for a proof already
split across the Git index and working tree. `git diff HEAD` recovered
that proof but omitted the untracked counterexample. A relative path in
a local note let a fresh agent also find an ignored proof and an external
example. Neither appeared in `git status`.

To check a staged file without disturbing later edits, the agent read
`git show :Fit.lean` from the exercise checkout and piped it to
`lake env lean -DautoImplicit=false -DwarningAsError=true --stdin` in
the prepared project. A complete prefix passed the same check even
though the full counterexample still had one open goal. Restoring the
selected files reproduced the goal. This tested recovery on one machine.

### P2.6.8 Sharing mathematical methods

The [method guidance](agent-workflow.md#p268-share-and-revise-methods)
asks whether another researcher can find the idea and its limits from a
different starting point. The [knowledge-map example](../docs/knowledge-map.md#移动子空间的正交投影)
uses terminology from geometry and least squares.

The slice needs a projection for varying tangent spaces. A least-squares
problem with fixed source space uses the related `ContinuousAt.starProjection_range`.
Both benefit from asking how an image varies under perturbation. The
second test also detects a rank drop, a limit on what transfers. A
fresh agent asked about least squares found the entry by searching for
`最小二乘`, checked the pinned declarations and identified the rank
condition without seeing the slice discussion.

**How far does the lesson transfer?** Extra parameters can destroy
injectivity while preserving the image. For a surjective linear map
$S$, the image of $A\circ S$ equals the image of $A$. The checked
least-squares example still works after this rewrite. Projection onto
the first coordinate provides a noninjective $S$. The same equality
works for [an invertible chart differential](#fixed-time-slice). This
justifies a local index update. It leaves continuity under other rank conditions
open and gives no general rule about which carrier to use in Lean.
