module

import LeanGeometry.Topology.OrbitCoveringLevel
import LeanGeometry.Topology.ShrinkerCoverTopology
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Util.AssertNoSorry

open LeanGeometry MulAction Set

section

variable {G E X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [ContinuousInv G] [TopologicalSpace E] [TopologicalSpace X] [MulAction G X]

example [PreconnectedSpace G] [MulAction G E] [ContinuousSMul G E] [ContinuousConstSMul G X]
    {p : E →[G] X} {D : Type*} [Group D] [MulAction D E]
    (hp : IsQuotientCoveringMap p D) (s : SubMulAction G X) [T2Space s]
    [SimplyConnectedSpace (orbitRel.Quotient G s)] [PathConnectedSpace (p ⁻¹' (s : Set X))]
    (hfix : ∀ (g : G) (y : E), p y ∈ s → g • p y = p y → g • y = y) :
    Function.Injective p :=
  injective_of_simplyConnectedSpace_levelQuotient hp s hfix

assert_no_sorry LeanGeometry.injective_of_simplyConnectedSpace_levelQuotient

example [PathConnectedSpace G] [LocallyPathConnectedSpace G] [ContinuousSMul G X]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → X}
    (hp : IsCoveringMap p) (hs : Function.Surjective p) (s : SubMulAction G X)
    [T2Space s] [LocallyPathConnectedSpace s] [SimplyConnectedSpace (orbitRel.Quotient G s)]
    (hpre : IsPreconnected (p ⁻¹' (s : Set X)))
    (hcomp : ∀ (g : G) (x : X), x ∈ s → g • x = x →
      ∃ z ∈ connectedComponentIn {w : X | g • w = w} x, ∀ a : G, a • z = z) :
    SimplyConnectedSpace X :=
  simplyConnectedSpace_of_simplyConnectedSpace_orbitQuotient hp hs s hpre hcomp

assert_no_sorry LeanGeometry.simplyConnectedSpace_of_simplyConnectedSpace_orbitQuotient

end

universe u

-- One real level of a circle-invariant function on a manifold, as in Proposition 3.10.
example (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [LocallyCompactSpace V]
    {X : Type u} [TopologicalSpace X] [ChartedSpace V X] [T2Space X] [ConnectedSpace X]
    [MulAction Circle X] [ContinuousSMul Circle X] (f : X → ℝ) (t : ℝ)
    (hinv : ∀ (g : Circle) x, f (g • x) = f x)
    [LocallyPathConnectedSpace (f ⁻¹' {t})]
    (hquot : let s : SubMulAction Circle X := ⟨f ⁻¹' {t}, fun g x hx ↦ (hinv g x).trans hx⟩
             SimplyConnectedSpace (orbitRel.Quotient Circle s))
    (hlevel : ∀ (Y : Type u) [TopologicalSpace Y] [T3Space Y]
      [LocallyPathConnectedSpace Y] [SimplyConnectedSpace Y] (p : Y → X),
      IsCoveringMap p → Function.Surjective p → IsConnected ((f ∘ p) ⁻¹' {t}))
    (hcomp : ∀ (g : Circle) (x : X), g • x = x →
      ∃ z ∈ connectedComponentIn {w : X | g • w = w} x, ∀ a : Circle, a • z = z) :
    SimplyConnectedSpace X := by
  let : LocallyPathConnectedSpace Circle :=
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).locallyPathConnectedSpace
  obtain ⟨Y, _, _, _, _, p, hp, hs⟩ := exists_simplyConnected_cover_of_chartedSpace V X
  let s : SubMulAction Circle X := ⟨f ⁻¹' {t}, fun g x hx ↦ (hinv g x).trans hx⟩
  let : SimplyConnectedSpace (orbitRel.Quotient Circle s) := hquot
  exact simplyConnectedSpace_of_simplyConnectedSpace_orbitQuotient hp hs s
    (hlevel Y p hp hs).isPreconnected (fun g x _ ↦ hcomp g x)
