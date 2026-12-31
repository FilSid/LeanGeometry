module

public import LeanGeometry.Geometry.Complex.FiniteLinearStabilizer
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Reflecting hyperplanes through a point under a change of charts

A local complex diffeomorphism equivariant for the point stabilizers carries
the distinct reflecting hyperplane germs bijectively to one another. Its
derivative identifies the corresponding linear spaces, and the isomorphism
of point stabilizers restricts to their pointwise fixing groups.
-/

public section
namespace LeanGeometry

open Filter
open scoped Manifold ContDiff Topology ENat

variable {H K E F : Type*} [Group H] [Group K]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (ρ : ContRepresentation ℂ H E) (τ : ContRepresentation ℂ K F)
    {z : E} {v : F}

local notation "R" => (ContRepresentation.toRepresentation ℂ H E ρ)
local notation "S" => (ContRepresentation.toRepresentation ℂ K F τ)

private theorem reflecting_through_iff [Finite H] (P : Submodule ℂ E) (a : E) :
    P ∈ (R).reflectingHyperplanes ∧ a ∈ P ↔
      Module.finrank ℂ (E ⧸ P) = 1 ∧
        ∃ g : (R).stabilizer a, (ρ g.val).toLinearMap.fixedSubmodule = P := by
  constructor
  · rintro ⟨hp, ha⟩
    obtain ⟨g, hg, rfl⟩ := (R).mem_reflectingHyperplanes.mp hp
    exact ⟨hg, ⟨g, ha⟩, rfl⟩
  · rintro ⟨hp, g, rfl⟩
    exact ⟨(R).mem_reflectingHyperplanes.mpr ⟨g.val, hp, rfl⟩, g.property⟩

private theorem map_fixed_of_intertwines (T : E ≃L[ℂ] F) (g : H) (k : K)
    (h : T.toContinuousLinearMap ∘L ρ g = τ k ∘L T.toContinuousLinearMap) :
    Submodule.orderIsoMapComap T.toLinearEquiv (ρ g).toLinearMap.fixedSubmodule =
      (τ k).toLinearMap.fixedSubmodule := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ρ g x = x at hx
    change τ k (T x) = T x
    exact (DFunLike.congr_fun h x).symm.trans (congrArg T hx)
  · intro hy
    obtain ⟨x, rfl⟩ := T.surjective y
    exact ⟨x, T.injective ((DFunLike.congr_fun h x).trans hy), rfl⟩

private theorem linearFixingSubgroup_le_stabilizer {P : Submodule ℂ E} (hz : z ∈ P) :
    linearFixingSubgroup ρ P ≤ (R).stabilizer z :=
  fun _ hg ↦ (mem_linearFixingSubgroup ρ).mp hg hz

private theorem card_of_subgroupOf_map {U P : Subgroup H} {V Q : Subgroup K}
    (hP : P ≤ U) (hQ : Q ≤ V) (φ : U ≃* V)
    (he : (P.subgroupOf U).map φ.toMonoidHom = Q.subgroupOf V) :
    Nat.card P = Nat.card Q := by
  let a := (Subgroup.subgroupOfEquivOfLe hP).symm
  let b := φ.subgroupMap (P.subgroupOf U)
  let c := (MulEquiv.subgroupCongr he).trans (Subgroup.subgroupOfEquivOfLe hQ)
  exact Nat.card_congr ((a.trans b).trans c).toEquiv

variable [Finite H] [Finite K]

/-- Equivariance on a neighborhood for the point stabilizers suffices to
match all reflecting hyperplanes through the given points, including at
intersections. The same neighborhood works for every matched pair. -/
theorem exists_reflectingHyperplanes_equiv
    {m : WithTop ℕ∞} (hm : m ≠ 0) {A : E → F}
    (ha : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, F) m A z)
    (φ : (R).stabilizer z ≃* (S).stabilizer v)
    (he : ∀ᶠ a in 𝓝 z, ∀ g : (R).stabilizer z, A (ρ g.val a) = τ (φ g).val (A a)) :
    ∃ e : {P // P ∈ (R).reflectingHyperplanes ∧ z ∈ P} ≃
        {Q // Q ∈ (S).reflectingHyperplanes ∧ v ∈ Q},
      (∀ g : (R).stabilizer z,
        (ρ g.val).toLinearMap.fixedSubmodule.map (fderiv ℂ A z).toLinearMap =
          (τ (φ g).val).toLinearMap.fixedSubmodule) ∧
      (∀ P, P.val.map (fderiv ℂ A z).toLinearMap = (e P).val ∧
        ((linearFixingSubgroup ρ P.val).subgroupOf ((R).stabilizer z)).map φ.toMonoidHom =
          (linearFixingSubgroup τ (e P).val).subgroupOf ((S).stabilizer v) ∧
        Nat.card (linearFixingSubgroup ρ P.val) = Nat.card (linearFixingSubgroup τ (e P).val)) ∧
      ∀ᶠ a in 𝓝 z, ∀ P, a ∈ P.val ↔ A a ∈ (e P).val := by
  have hi : (fderiv ℂ A z).IsInvertible := by
    have h := ha.isInvertible_mfderiv hm
    rw [mfderiv_eq_fderiv] at h
    exact h
  obtain ⟨T, hT⟩ := hi
  let M := Submodule.orderIsoMapComap T.toLinearEquiv
  have hfixed (g : (R).stabilizer z) :
      M (ρ g.val).toLinearMap.fixedSubmodule = (τ (φ g).val).toLinearMap.fixedSubmodule := by
    apply map_fixed_of_intertwines
    have hfix : ρ g.val z = z := g.property
    have hA : DifferentiableAt ℂ A z := (ha.mdifferentiableAt hm).differentiableAt
    have hA' : DifferentiableAt ℂ A (ρ g.val z) := by rwa [hfix]
    have heq : A ∘ ρ g.val =ᶠ[𝓝 z] τ (φ g).val ∘ A := he.mono fun _ hx ↦ hx g
    have h₁ := hA'.hasFDerivAt.comp z (ρ g.val).hasFDerivAt
    have h₂ := (τ (φ g).val).hasFDerivAt.comp z hA.hasFDerivAt
    have hd := (h₁.congr_of_eventuallyEq heq.symm).unique h₂
    rw [hfix] at hd
    rw [hT]
    exact hd
  have hmem (P : Submodule ℂ E) :
      P ∈ (R).reflectingHyperplanes ∧ z ∈ P ↔ M P ∈ (S).reflectingHyperplanes ∧ v ∈ M P := by
    rw [reflecting_through_iff, reflecting_through_iff,
      (Submodule.Quotient.equiv P (M P) T.toLinearEquiv rfl).finrank_eq]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨φ g, (hfixed g).symm⟩
    · rintro ⟨k, hk⟩
      obtain ⟨g, rfl⟩ := φ.surjective k
      exact ⟨g, M.injective ((hfixed g).trans hk)⟩
  let e : {P // P ∈ (R).reflectingHyperplanes ∧ z ∈ P} ≃
      {Q // Q ∈ (S).reflectingHyperplanes ∧ v ∈ Q} :=
    Equiv.subtypeEquiv M.toEquiv hmem
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [← hT]
    exact hfixed
  · intro P
    have hp : ((linearFixingSubgroup ρ P.val).subgroupOf ((R).stabilizer z)).map φ.toMonoidHom =
        (linearFixingSubgroup τ (e P).val).subgroupOf ((S).stabilizer v) := by
      ext k
      obtain ⟨g, rfl⟩ := φ.surjective k
      refine Iff.trans (Subgroup.mem_map_iff_mem (f := φ.toMonoidHom) (x := g) φ.injective) ?_
      rw [Subgroup.mem_subgroupOf,
        Subgroup.mem_subgroupOf, mem_linearFixingSubgroup, mem_linearFixingSubgroup]
      change _ ↔ M P.val ≤ (τ (φ g).val).toLinearMap.fixedSubmodule
      rw [← hfixed, M.le_iff_le]
    refine ⟨?_, hp, card_of_subgroupOf_map ?_ ?_ φ hp⟩
    · rw [← hT]
      rfl
    · exact linearFixingSubgroup_le_stabilizer ρ P.property.2
    · exact linearFixingSubgroup_le_stabilizer τ (e P).property.2
  · have hl : ∀ᶠ a in 𝓝 z, ha.localInverse (A a) = a := ha.localInverse_eventuallyEq_left
    have hl' : ∀ᶠ a in 𝓝 z, ∀ g : (R).stabilizer z, ha.localInverse (A (ρ g.val a)) = ρ g.val a := by
      refine eventually_all.mpr fun g ↦ ?_
      have ht : Tendsto (ρ g.val) (𝓝 z) (𝓝 z) := by
        have hfix : ρ g.val z = z := g.property
        simpa only [hfix] using (ρ g.val).continuous.tendsto z
      exact ht.eventually hl
    filter_upwards [he, hl, hl'] with a heq hleft hleft'
    rintro ⟨P, hP⟩
    obtain ⟨-, g, hg⟩ := (reflecting_through_iff ρ P z).mp hP
    change a ∈ P ↔ A a ∈ M P
    rw [← hg, hfixed]
    change ρ g.val a = a ↔ τ (φ g).val (A a) = A a
    rw [← heq]
    exact ⟨congrArg A, fun h ↦ (hleft' g).symm.trans ((congrArg ha.localInverse h).trans hleft)⟩

end LeanGeometry
