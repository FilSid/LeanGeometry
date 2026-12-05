module

public import LeanGeometry.Ilmanen1995.MaterialBoundaryOrientationComparison

/-! # The actual endpoint table read from a boundary occurrence homeomorphism -/

namespace LeanGeometry.Ilmanen1995

open Function Set

local notation "I" => unitInterval

variable {M : Type*} [TopologicalSpace M] {A : Set M} {S : Type} [TopologicalSpace S]

/-- Every endpoint of a shore in an exact occurrence homeomorphism has precisely
two ports. This remains true for a loop whose two ports belong to one shore. -/
public theorem materialShoreEndpoint_two_ports_of_occurrenceHomeomorph
    (lift : S → I → ↥(MaterialCutOpen.boundary A)) (start : S → Bool) (next : Equiv.Perm S)
    (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary A))
    (hH : ∀ d t, H (slitBoundaryPoint next d t) = slitDirectedEdgePath lift (d, start d) t)
    (u : S × Bool) : Nonempty (Bool ≃
      {v : S × Bool // materialShoreEndpoint lift v = materialShoreEndpoint lift u}) := by
  let initial (d : S) : S × Bool := (d, start d)
  let terminal (d : S) : S × Bool := (d, !start d)
  let corner (p : S × Bool) : S := if p.2 = start p.1 then p.1 else next p.1
  have hInitial (d : S) : slitDirectedEdgePath lift (d, start d) 0 =
      materialShoreEndpoint lift (initial d) := by
    change _ = materialShoreEndpoint lift (d, start d)
    cases start d <;> simp [slitDirectedEdgePath, materialShoreEndpoint]
  have hTerminal (d : S) : slitDirectedEdgePath lift (d, start d) 1 =
      materialShoreEndpoint lift (terminal d) := by
    change _ = materialShoreEndpoint lift (d, !start d)
    cases start d <;> simp [slitDirectedEdgePath, materialShoreEndpoint]
  have hRead (p : S × Bool) :
      materialShoreEndpoint lift p = H (slitBoundaryCorner next (corner p)) := by
    rcases p with ⟨d,b⟩
    by_cases hd : b = start d
    · subst b
      rw [(hInitial d).symm]
      simp only [corner, ite_true]
      exact (hH d 0).symm
    · have hb : b = !start d := (Bool.not_eq.mpr (Ne.symm hd)).symm
      rw [show (d,b) = terminal d from Prod.ext rfl hb, (hTerminal d).symm, ← hH,
        slitBoundaryPoint_end]
      congr 2
      simp [corner, terminal]
  have hKey (v : S × Bool) :
      materialShoreEndpoint lift v = materialShoreEndpoint lift u ↔ corner v = corner u := by
    rw [hRead v, hRead u]
    exact (H.injective.comp (slitBoundaryCorner_injective next)).eq_iff
  let c := corner u
  let ports (b : Bool) :
      {v : S × Bool // materialShoreEndpoint lift v = materialShoreEndpoint lift u} :=
    if b then ⟨terminal (next.symm c), (hKey _).mpr (by simp [corner, terminal, c])⟩
    else ⟨initial c, (hKey _).mpr (by simp [corner, initial, c])⟩
  refine ⟨Equiv.ofBijective ports ⟨?_, ?_⟩⟩
  · have hNe : initial c ≠ terminal (next.symm c) := by
      intro he
      have hc : c = next.symm c := congrArg Prod.fst he
      have hf : start c = !start (next.symm c) := congrArg Prod.snd he
      rw [← hc] at hf
      exact (Bool.not_eq_self _).mp hf.symm
    intro d b he
    cases d <;> cases b
    · rfl
    · exact (hNe (congrArg Subtype.val he)).elim
    · exact (hNe (congrArg Subtype.val he.symm)).elim
    · rfl
  · rintro ⟨⟨d,b⟩, h⟩
    have hc := (hKey (d,b)).mp h
    by_cases hb : b = start d
    · have hd : d = c := by simpa [corner, hb] using hc
      exact ⟨false, Subtype.ext (Prod.ext hd.symm (hd ▸ hb.symm))⟩
    · have hd : next d = c := by simpa [corner, hb] using hc
      have hD : next.symm c = d := by rw [← hd, next.symm_apply_apply]
      have hB : (!start (next.symm c)) = b := by rw [hD]; exact Bool.not_eq.mpr (Ne.symm hb)
      exact ⟨true, Subtype.ext (Prod.ext hD hB)⟩

/-- An exact occurrence presentation already supplies the two-port table.
Consequently the lifted splice joins alone suffice to read the canonical
splice successor on the actual fine boundary. -/
public theorem exists_materialBoundaryOccurrenceHomeomorph_for_cycleSplice_of_exact_presentation
    [DiscreteTopology S] {D : Type}
    (p : Equiv.Perm D) {a b : D} (e : D ⊕ Bool ≃ S)
    (start : D → Bool) (fresh : Bool → Bool)
    (lift : S → I → ↥(MaterialCutOpen.boundary A))
    (hJoin : ∀ z, materialShoreEndpoint lift (e z, !(Sum.elim start fresh z)) =
      materialShoreEndpoint lift (e (slitBoundaryCycleSplice p a b z),
        Sum.elim start fresh (slitBoundaryCycleSplice p a b z)))
    (other : S → Bool) (alt : Equiv.Perm S)
    (H : SlitBoundaryOccurrence alt ≃ₜ ↥(MaterialCutOpen.boundary A))
    (hH : ∀ d t, H (slitBoundaryPoint alt d t) = slitDirectedEdgePath lift (d, other d) t) :
    ∃ (next : Equiv.Perm S) (J : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary A)),
      (∀ z, next (e z) = e (slitBoundaryCycleSplice p a b z)) ∧
      ∀ z t, J (slitBoundaryPoint next (e z) t) =
        slitDirectedEdgePath lift (e z, Sum.elim start fresh z) t :=
  exists_materialBoundaryOccurrenceHomeomorph_for_cycleSplice p e start fresh lift
    (materialShoreEndpoint_two_ports_of_occurrenceHomeomorph lift other alt H hH) hJoin other alt H hH

end LeanGeometry.Ilmanen1995
