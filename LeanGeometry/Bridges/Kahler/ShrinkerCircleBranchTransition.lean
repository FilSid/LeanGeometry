module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleTransitionLevel
public import LeanGeometry.Geometry.Complex.ReflectingHyperplaneTransition

/-! # Branches through a lift of a point in a circle reduction

For a chosen equivariant holomorphic change of charts, the corresponding
reflecting hyperplanes have the same pointwise stabilizer in the original
circle. Their projections agree on the whole overlap of the two charts.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter Set MulAction KAWA
open scoped Manifold ContDiff Topology

private theorem map_eq_of_subgroupOf_map {G : Type*} [Group G] {H K : Subgroup G}
    {U P : Subgroup H} {V Q : Subgroup K} (hP : P ≤ U) (hQ : Q ≤ V)
    (φ : U ≃* V) (hφ : ∀ h, (φ h).val.val = h.val.val)
    (he : (P.subgroupOf U).map φ.toMonoidHom = Q.subgroupOf V) :
    P.map H.subtype = Q.map K.subtype := by
  have hc : (K.subtype.comp V.subtype).comp φ.toMonoidHom = H.subtype.comp U.subtype :=
    MonoidHom.ext hφ
  calc
    P.map H.subtype = ((P.subgroupOf U).map U.subtype).map H.subtype := by
      rw [Subgroup.map_subgroupOf_eq_of_le hP]
    _ = ((Q.subgroupOf V).map V.subtype).map K.subtype := by
      rw [← he, Subgroup.map_map, Subgroup.map_map, Subgroup.map_map, hc]
    _ = Q.map K.subtype := by rw [Subgroup.map_subgroupOf_eq_of_le hQ]

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (n - 1) → ℂ)
local notation "K" => 𝓘(ℂ, E)
local notation "R" => (ContRepresentation.toRepresentation ℂ (stabilizer Circle x.val) E C.ρ)
local notation "S" => (ContRepresentation.toRepresentation ℂ (stabilizer Circle x'.val) E D.ρ)

/-- A chart transition identifies the branches through its lifts, their
ramification orders, and the germs of their equations as zero sets.
Only the two point stabilizers need to be identified. -/
theorem exists_branch_equiv_of_transition {z v : E} {A : E → E}
    (ha : IsLocalDiffeomorphAt K K ω A z)
    (φ : (R).stabilizer z ≃* (S).stabilizer v)
    (hφ : ∀ h, (φ h).val.val = h.val.val)
    (he : ∀ᶠ a in 𝓝 z, ∀ h : (R).stabilizer z, A (C.ρ h.val a) = D.ρ (φ h).val (A a)) :
    letI := C.finite
    letI := D.finite
    ∃ e : {P // P ∈ (R).reflectingHyperplanes ∧ z ∈ P} ≃
        {Q // Q ∈ (S).reflectingHyperplanes ∧ v ∈ Q},
      (∀ P, P.val.map (fderiv ℂ A z).toLinearMap = (e P).val ∧
        C.branch P.val ∩ D.V = C.V ∩ D.branch (e P).val ∧
        (linearFixingSubgroup C.ρ P.val).map (stabilizer Circle x.val).subtype =
          (linearFixingSubgroup D.ρ (e P).val).map (stabilizer Circle x'.val).subtype ∧
        Nat.card (linearFixingSubgroup C.ρ P.val) = Nat.card (linearFixingSubgroup D.ρ (e P).val)) ∧
      ∀ᶠ a in 𝓝 z, ∀ P, a ∈ P.val ↔ A a ∈ (e P).val := by
  let := C.finite
  let := D.finite
  obtain ⟨e, hf, hp, hg⟩ := exists_reflectingHyperplanes_equiv C.ρ D.ρ (by simp) ha φ he
  refine ⟨e, fun P ↦ ?_, hg⟩
  obtain ⟨hm, hs, hc⟩ := hp P
  refine ⟨hm, ?_, map_eq_of_subgroupOf_map ?_ ?_ φ hφ hs, hc⟩
  · obtain ⟨g, -, hP⟩ := (R).mem_reflectingHyperplanes.mp P.property.1
    have hz : z ∈ ((R) g).fixedSubmodule := hP.symm ▸ P.property.2
    let h : (R).stabilizer z := ⟨g, hz⟩
    have h₁ : (C.ρ h.val).toLinearMap.fixedSubmodule = P.val := hP
    have h₂ : (D.ρ (φ h).val).toLinearMap.fixedSubmodule = (e P).val := by
      rw [← hf, h₁, hm]
    rw [← h₁, ← h₂, C.branch_fixedSubmodule, D.branch_fixedSubmodule, hφ,
      inter_assoc, inter_comm _ D.V]
  · exact fun _ h ↦ (mem_linearFixingSubgroup C.ρ).mp h P.property.2
  · exact fun _ h ↦ (mem_linearFixingSubgroup D.ρ).mp h (e P).property.2

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
