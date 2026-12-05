module

public import LeanGeometry.Ilmanen1995.SlitBoundaryCircle

/-! # A whole cut-open boundary with one cycle is a circle -/

namespace LeanGeometry.Ilmanen1995

/-- A finite occurrence with one cycle is a circle as a whole, without
identifying distinct visits to the same material point. -/
public theorem exists_slitBoundary_homeomorph_addCircle_of_card_one
    {D : Type*} [Finite D] [TopologicalSpace D] [DiscreteTopology D]
    (next : Equiv.Perm D) (hOne : Nat.card (EdgeSideOrbit next) = 1) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (SlitBoundaryOccurrence next ≃ₜ AddCircle (n : ℝ)) := by
  obtain ⟨c,hc⟩ := Nat.card_eq_one_iff_exists.mp hOne
  obtain ⟨n,hn,_,J,_,_⟩ := exists_slitBoundary_cycle_homeomorph_addCircle next c
  let whole : SlitBoundaryOccurrence next ≃ₜ
      {x : SlitBoundaryOccurrence next // slitBoundaryCycle next x = c} :=
    { toEquiv := ⟨fun z ↦ ⟨z,hc _⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  exact ⟨n,hn,⟨whole.trans J⟩⟩

end LeanGeometry.Ilmanen1995
