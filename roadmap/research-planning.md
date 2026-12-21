# From a mathematical source to the next proof

The [research workflow](agent-workflow.md#p21-continuous-research-with-two-supporting-modes)
already uses a [short roadmap](README.md), [milestones](../docs/acceptance.md#choosing-milestones)
and [plain language](../examples/starter/README.md#working-from-a-roadmap).
The [proof reader](../examples/proof-view/README.md) links a source argument
to compiled evidence. Task selection uses the [research skill](../.agents/skills/geometry-research/SKILL.md).
The [automation memo](#automation-memo) records two deferred tools.

## How much structure earns its keep?

Follow [Brakke flow by subject](README.md#existing-results-and-proposed-work)
or [GMT-stack by source](../papers/GMT-stack/README.md#local-brakke-flow).
Both lead to [the same open problem](gmt-and-mcf.md#first-joint-theorem).
A researcher can read the four milestones and stop there. A contributor
can try the [slice calculation](#weight-of-a-smooth-slice) and see exactly
what input is missing. A reviewer can compare the proposed endpoint with
the cited proof and the actual local flow definition.

If the index becomes hard to navigate, first try generating an index from
existing links and headings. Keep decisions about mathematical necessity
with the reader. A citation alone might indicate context or an alternative.

### P2.3.1 From the source to a first test

Start from the researcher's own words or an existing topic roadmap.
Preserve the requested [coverage](#how-much-to-plan), order and proof
requirements. A few sentences on the goal and available evidence can
suffice. Start work as soon as you can name a test and what it will settle.

For example, aim to prove that blow-ups converge to a plane of multiplicity
one almost everywhere on a measurable, countably rectifiable set of locally
finite Hausdorff measure. At a
half-plane edge the cone condition holds but the density is only one half.
Try the [small-remainder transfer](gmt-and-mcf.md#resuming-the-tangent-plane-problem)
from a chart piece first. This leaves measurable selection for a separate step.

For a larger project, sketch the main results and detail only the current
milestone. The agent may promote a necessary intermediate result to a
[milestone](../docs/acceptance.md#choosing-milestones) for its mathematical
significance or independent reuse. In 14.6.2 a general transport theorem
could merit its own review. A one-line application of the marginal identity
usually belongs with the slice proof. Link shared results from other topics.
[Close the roadmap](agent-workflow.md#closing-a-roadmap) once all its
goals pass independent acceptance.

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

**P2.3.2 Joint view.** Generate a page on demand for an important result
or teaching example. Begin with the claim, idea and scope. Explain the
mathematical steps, then let readers expand the corresponding Lean
proofs. Keep routine helpers reachable from those proofs. A single
sentence about a multiplicity-one slice can require results on tangent planes,
rectifiability and area. One Lean lemma can serve many source steps.

- Keep versioned source nodes, alternatives and gaps in the reviewed graph.
- Derive declaration references at the selected Lean revision. Show module
  imports separately for build and test impact.
- An agent can propose links by mathematical step. A reviewer checks them
  against the cited version. Explain in prose whether Lean proves the same
  result, a generalization with a tested specialization, or a restricted
  case. Describe any change of argument separately. Distinguish an
  unresolved correspondence from a gap in the source. Recheck affected
  links and clients after changes.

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

**In this checkout**, follow the requested milestones in the agreed order.
An ordered plan may leave no choice of milestone. Within one milestone
there can still be a choice of proof step. If the proof is fully specified
and all inputs work, just follow it. Where the order is open, prefer a
decisive test of a route or a shared input to several milestones.

For instance, when asked to settle the slice first, try the plane map.
If someone else is proving its measurability, check the chart cover needed
for rectifiability. Do not move to transport outside the requested scope.
If the whole proposition is in scope with no fixed order, transport may
also be useful while waiting. One lead can make these decisions from prose.

### What we learned from existing workflows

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

### Automation memo

**Defer a separate eligibility filter.** Our four roadmap documents are
prose. They supply neither a definitive list of prerequisite edges nor
live ownership. Revisit when repeatedly finding the next step takes
substantial time and stable inputs are available without a second ledger.
First compare against the seven cases above and a real handoff. Check
missed obligations, duplicate work and time to a usable proof.
A read-only filter could list tasks
whose explicit prerequisites on the chosen route have been checked,
exclude completed or claimed tasks and explain why others are waiting.
Unknown inputs or partial proofs require follow-up before downstream use.
An intermediate lemma on the working branch can support a local client
after verification. Formal delivery still needs independent review and full
checks. The agent judges mathematical priority among eligible steps.

**Defer a claim service.** Revisit if independent sessions repeatedly
duplicate work despite checking issues and PRs. [FLT's issue process](https://github.com/ImperialCollegeLondon/FLT/blob/c507a322670425d83dfe50d92647a4a3a6e35812/CONTRIBUTING.md#L14-L23)
illustrates assignment and release. A service could reserve a task for one
owner at a time, release it at handoff or let a stale reservation expire.
A claim only records who is working. A single lead can coordinate assignments
directly and recheck ownership before handing work out.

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
verified inputs in the current checkout? For the slice below, testing
the general weight identity can precede proving measurability of the
actual tangent plane. Until the latter is proved, the specialized application
remains open. A draft stays isolated. Recheck affected clients on interface
changes and use the existing acceptance procedure at delivery. This needs
no Blueprint installation or four-state workflow.

## How much to plan

Let the requested outcome guide the first test.

| Input | First decision | Example of a first useful result |
| --- | --- | --- |
| Paper | Pin the edition, corrections and requested claims. Work backwards from the precise conclusions. | An important intermediate proposition under its original assumptions. |
| Book | Identify the assigned chapters or results and their conventions. | A comparison theorem with a model space where equality holds. |
| Lecture notes | Locate the requested argument and check which steps the lecturer left implicit. | A proof of an omitted step under the stated hypotheses. |
| Stack or other evolving reference | Pin the revision and stable tags. Follow relevant references and check conventions at each transition. | A local definition and an example distinguishing it from a competing definition. |
| Personal conjecture | Make the proposed statement precise and probe examples and counterexamples. | A necessary special case or a counterexample identifying a missing hypothesis. |
| Systematic development of a theory | Choose the central definitions and the first results that will use them. | The weight of a varifold and a calculation on a plane. |

For a whole book or chapter, a link to the chosen edition's statement
index can specify the coverage. Each assigned result stays in scope even
if the last theorem never calls it. If the assignment is one theorem, a
cited chapter is a source of candidates. A source passage that cannot be
checked remains an explicit limit on fidelity.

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
   works, then one that unblocks several users. While waiting, stay
   within the agreed scope and order. Leave an unrelated easy lemma aside.
4. **Split at usable statements.** In [opt-in parallel work](agent-workflow.md#p24-coordinate-around-mathematical-statements),
   give each worker the hypotheses, conclusion, available declarations,
   intended client and files they own. Keep the same conventions and
   witnesses throughout. For example,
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
| An existing declaration passes the typed client and axiom check | Use it directly. Cite the import and application, remove the redundant proof task and reconsider its users. |
| A result would work after a change of representation | Prove the needed implication with explicit hypotheses. Test the original client again. |
| A promising declaration occurs only on another revision, or uses an extra axiom | Keep a candidate link. Preserve the current pins and leave the obligation open. |
| A counterexample defeats one route | Keep the counterexample and try a remaining route. A counterexample to the target itself requires a mathematical decision. |
| A declaration or source assumption changes | Rebuild affected clients and revisit comparisons that used that assumption. Keep unrelated work moving. |
| Another contributor has the same task | Coordinate reuse or work on an independent prerequisite. Test the integrated version before relying on it. |

For an assigned source result, retain its place in the coverage record.
Show how the existing theorem gives the exact conclusion under the original
hypotheses. Credit the upstream proof. Do not plan a second formalization
or a new public name solely to mark progress. Keep the
[review evidence](../docs/acceptance.md#issue-the-result-automatically) with
the result. For example,
[restricting spatial weight](../docs/knowledge-map.md#varifold-restriction)
is a call to Mathlib. Any geometric conclusions about the restricted
measure still need their own justification.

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

Now run the following block in its own file. This uses the actual position
and area measure of `GeneralSmoothFlow`. Smoothness gives continuity of
position at any fixed time in the domain, including any endpoints.

```lean
module

import LeanGeometry.MeanCurvatureFlow.Material
import LeanGeometry.GMT.Varifold.Basic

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
```

In this example [the direct references](#who-uses-lean-dependencies)
include `GeneralSmoothFlow.smooth_position` and `Measure.fst_map_prodMk₀`.
The import also provides `Measure.fst_map_prodMk`. It does not occur
directly in this proof.

The formula holds for **any** almost everywhere measurable plane map
`T`. In particular it cannot certify that `T` is tangent. Return to the
[next test](gmt-and-mcf.md#first-joint-theorem) to supply that map. A
multiple covering also satisfies this calculation, so identifying the
weight with unweighted Hausdorff area still needs a separate argument.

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
