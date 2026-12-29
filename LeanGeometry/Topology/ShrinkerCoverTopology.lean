module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed
import TauCeti.AlgebraicTopology.UniversalCover.Covering
import TauCeti.Geometry.Manifold.Instances.Comap
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.SeparatedMap

/-! # Universal covers and proper lifted potentials

A connected Hausdorff manifold admits a simply connected cover in the
same universe. A proper function on the cover that factors through the
projection makes all fibers finite. If the projection is noninjective,
a prime-order deck transformation then acts freely.
-/

public section

namespace LeanGeometry

open Set

universe u

/-- A connected Hausdorff space with charts in a locally compact real
normed space has a simply connected covering with regular total space. -/
theorem exists_simplyConnected_cover_of_chartedSpace (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    (X : Type u) [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [ConnectedSpace X] :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T3Space Y)
      (_ : LocallyPathConnectedSpace Y) (_ : SimplyConnectedSpace Y) (p : Y → X),
      IsCoveringMap p ∧ Function.Surjective p := by
  let I := modelWithCornersSelf ℝ E
  let := I.locallyPathConnectedSpace_of_chartedSpace X
  let := I.semilocallySimplyConnectedSpace X
  let := I.pathConnectedSpace X
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let Y := TauCeti.UniversalCover x₀
  have hp := TauCeti.UniversalCover.isCoveringMap x₀
  let : T2Space Y := hp.t2Space
  let : ChartedSpace E Y := hp.isLocalHomeomorph.chartedSpaceComap
  let : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace E Y
  refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance,
    TauCeti.UniversalCover.proj, hp, fun x ↦ ?_⟩
  change x ∈ range (TauCeti.UniversalCover.proj (x₀ := x₀))
  rw [TauCeti.UniversalCover.range_proj]
  exact PathConnectedSpace.joined x₀ x

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X}

/-- A fiber lies in a compact level set of the lifted function. Only
the base needs closed singletons. -/
theorem finite_fiber_of_isProperMap_comp [T1Space X] {Z : Type*} [TopologicalSpace Z]
    {f : X → Z} (hp : IsCoveringMap p) (hf : IsProperMap (f ∘ p)) (x : X) :
    Finite (p ⁻¹' {x}) := by
  have hk : IsCompact (p ⁻¹' {x}) :=
    (hf.isCompact_preimage (isCompact_singleton (x := f x))).of_isClosed_subset
      (isClosed_singleton.preimage hp.continuous) (fun _ hy ↦ congrArg f hy)
  exact (hk.finite ⟨(hp x).discreteTopology_fiber⟩).to_subtype

omit [TopologicalSpace X] in
private theorem deck_pow {d : Y ≃ₜ Y} (hd : ∀ y, p (d y) = p y) (k : ℕ) (y : Y) :
    p ((d ^ k) y) = p y := by
  induction k with
  | zero => rw [pow_zero, Homeomorph.one_apply]
  | succ k ih => rw [pow_succ', Homeomorph.mul_apply, hd, ih]

private theorem deck_eq_of_apply_eq [PreconnectedSpace Y] (hp : IsCoveringMap p)
    {d e : Y ≃ₜ Y} (hd : ∀ y, p (d y) = p y) (he : ∀ y, p (e y) = p y)
    (y : Y) (hy : d y = e y) : d = e := by
  have hcomp : p ∘ d = p ∘ e := funext fun y ↦ (hd y).trans (he y).symm
  exact Homeomorph.ext (congrFun (hp.eq_of_comp_eq d.continuous e.continuous hcomp y hy))

private theorem deck_isOfFinOrder [PreconnectedSpace Y] (hp : IsCoveringMap p)
    (y : Y) (hfin : Finite (p ⁻¹' {p y})) {d : Y ≃ₜ Y} (hd : ∀ y, p (d y) = p y) :
    IsOfFinOrder d := by
  let orbit : ℕ → p ⁻¹' {p y} := fun k ↦ ⟨(d ^ k) y, deck_pow hd k y⟩
  by_contra h
  apply not_injective_infinite_finite orbit
  intro m n hmn
  exact injective_pow_iff_not_isOfFinOrder.mpr h
    (deck_eq_of_apply_eq hp (deck_pow hd m) (deck_pow hd n) y (congrArg Subtype.val hmn))

variable [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]

/-- A noninjective simply connected covering with finite fibers admits
a deck transformation of prime order. No nonidentity power fixes a point. -/
theorem exists_prime_order_deck_of_not_injective (hp : IsCoveringMap p)
    (hfin : ∀ x, Finite (p ⁻¹' {x})) (h : ¬ Function.Injective p) :
    ∃ d : Y ≃ₜ Y, (∀ y, p (d y) = p y) ∧ Nat.Prime (orderOf d) ∧
      ∀ k : ℕ, ¬ orderOf d ∣ k → ∀ y, (d ^ k) y ≠ y := by
  obtain ⟨y, z, hyz, hne⟩ := Function.not_injective_iff.mp h
  obtain ⟨g, hg, hpg⟩ :=
    hp.exists_homeomorph_comp_eq_of_simplyConnectedSpace hp hyz (rfl : p z = p z)
  have hg' : g ≠ 1 := fun hg1 ↦ hne ((congrArg (fun e : Y ≃ₜ Y ↦ e y) hg1).symm.trans hg)
  have hdeck : ∀ t, p (g t) = p t := congrFun hpg
  have hn := (deck_isOfFinOrder hp y (hfin (p y)) hdeck).orderOf_pos.ne'
  obtain ⟨q, hq, hdiv⟩ := Nat.exists_prime_and_dvd (orderOf_eq_one_iff.not.mpr hg')
  let d := g ^ (orderOf g / q)
  have hd : ∀ t, p (d t) = p t := deck_pow hdeck _
  refine ⟨d, hd, (orderOf_pow_orderOf_div hn hdiv).symm ▸ hq, ?_⟩
  intro k hk t hfix
  exact hk (orderOf_dvd_iff_pow_eq_one.mpr
    (deck_eq_of_apply_eq hp (deck_pow hd k) (fun _ ↦ rfl) t hfix))

/-- To establish simple connectivity from a simply connected covering
and a proper lifted potential, it suffices to exclude free prime-order
deck actions on that covering. -/
theorem simplyConnectedSpace_of_no_prime_order_deck [T1Space X]
    {Z : Type*} [TopologicalSpace Z] {f : X → Z} (hp : IsCoveringMap p)
    (hs : Function.Surjective p) (hf : IsProperMap (f ∘ p))
    (hdeck : ∀ d : Y ≃ₜ Y, (∀ y, p (d y) = p y) → Nat.Prime (orderOf d) →
      (∀ k : ℕ, ¬ orderOf d ∣ k → ∀ y, (d ^ k) y ≠ y) → False) :
    SimplyConnectedSpace X := by
  have hinj : Function.Injective p := by
    by_contra h
    obtain ⟨d, hd, hq, hfree⟩ := exists_prime_order_deck_of_not_injective hp
      (finite_fiber_of_isProperMap_comp hp hf) h
    exact hdeck d hd hq hfree
  let e := hp.isLocalHomeomorph.toHomeomorphOfBijective ⟨hinj, hs⟩
  exact e.toHomotopyEquiv.simplyConnectedSpace_iff.mp inferInstance

end LeanGeometry
