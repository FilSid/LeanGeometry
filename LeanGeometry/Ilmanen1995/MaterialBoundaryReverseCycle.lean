module

public import LeanGeometry.Ilmanen1995.MaterialBoundaryExactEndpointTable
public import LeanGeometry.Ilmanen1995.SlitBoundaryCycleReorientation

/-! # Actual old corner visits after reversing an occurrence cycle -/

namespace LeanGeometry.Ilmanen1995

open Function Set

local notation "I" => unitInterval

variable {M : Type*} [TopologicalSpace M] {A : Set M}
  {D : Type} [TopologicalSpace D] [DiscreteTopology D]

open scoped Classical in
/-- Reverse one cycle of an existing actual boundary presentation. Each shore
has the prescribed literal readout in the new orientation. At a reversed
corner the new outgoing visit is the old predecessor. This visit represents
the identical lifted point, even when other visits share its projection. -/
public theorem exists_materialBoundaryOccurrenceHomeomorph_reverseCycle
    (lift : D → I → ↥(MaterialCutOpen.boundary A)) (start : D → Bool)
    (p : Equiv.Perm D) (b : D) (H : SlitBoundaryOccurrence p ≃ₜ ↥(MaterialCutOpen.boundary A))
    (hH : ∀ d t, H (slitBoundaryPoint p d t) = slitDirectedEdgePath lift (d, start d) t) :
    let q := slitBoundaryCycleReverse p b
    let f := slitBoundaryCycleReverseStart p b start
    ∃ J : SlitBoundaryOccurrence q ≃ₜ ↥(MaterialCutOpen.boundary A),
      (∀ d t, J (slitBoundaryPoint q d t) = slitDirectedEdgePath lift (d, f d) t) ∧
      (∀ d, J (slitBoundaryCorner q (if p.SameCycle b d then p.symm d else d)) =
        H (slitBoundaryCorner p d)) := by
  classical
  intro q f
  obtain ⟨pair, hInv, _, hPair⟩ := exists_materialShoreEndpointPairing lift
    (materialShoreEndpoint_two_ports_of_occurrenceHomeomorph lift start p H hH)
  have hStart (d : D) : slitDirectedEdgePath lift (d, start d) 0 =
      materialShoreEndpoint lift (d, start d) := by
    cases start d <;> simp [slitDirectedEdgePath, materialShoreEndpoint]
  have hFinish (d : D) : slitDirectedEdgePath lift (d, start d) 1 =
      materialShoreEndpoint lift (d, !start d) := by
    cases start d <;> simp [slitDirectedEdgePath, materialShoreEndpoint]
  have hJoin (d : D) : materialShoreEndpoint lift (d, !start d) =
      materialShoreEndpoint lift (p d, start (p d)) := by
    rw [← hFinish, ← hStart, ← hH, ← hH, slitBoundaryPoint_end]
    rfl
  have hp (d : D) : pair (d, !start d) = (p d, start (p d)) := by
    rcases (hPair _ _).mp (hJoin d).symm with he | he
    · have hd : p d = d := congrArg Prod.fst he
      have hf : start (p d) = !start d := congrArg Prod.snd he
      rw [hd] at hf
      exact ((Bool.not_eq_self _).mp hf.symm).elim
    · exact he.symm
  have hq : ∀ d, pair (d, !f d) = (q d, f (q d)) :=
    materialBoundaryOrientation_reverseCycle_step pair hInv p b start hp
  obtain ⟨K, hK⟩ := exists_materialBoundaryOrientation_homeomorph pair hInv f start q p hq hp
  refine ⟨K.trans H, ?_, ?_⟩
  · intro d t
    change H (K (slitBoundaryPoint q d t)) = _
    rw [hK, hH]
    cases f d <;> cases start d <;> simp [slitDirectedEdgePath]
  · intro d
    change H (K (slitBoundaryPoint q _ 0)) = H (slitBoundaryCorner p d)
    apply congrArg H
    rw [hK]
    by_cases hd : p.SameCycle b d
    · have hf : f (p.symm d) ≠ start (p.symm d) := by
        simp [f, slitBoundaryCycleReverseStart, hd]
      rw [ite_eq_left hd, ite_eq_right hf, unitInterval.symm_zero, slitBoundaryPoint_end, p.apply_symm_apply]
    · have hf : f d = start d := by simp [f, slitBoundaryCycleReverseStart, hd]
      rw [ite_eq_right hd, ite_eq_left hf]
      rfl

end LeanGeometry.Ilmanen1995
