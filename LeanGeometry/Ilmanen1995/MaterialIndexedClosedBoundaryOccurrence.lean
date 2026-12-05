module

public import LeanGeometry.Ilmanen1995.MaterialClosedShoreOccurrenceReadout
public import LeanGeometry.Ilmanen1995.MaterialGeneratedBoundaryOccurrence

/-! # Assembly of actual closed shores with arbitrary physical labels -/

namespace LeanGeometry.Ilmanen1995

open Function Set

local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1
local notation "inUnit" => MaterialCutOpen.openUnitParam

/-- The actual paired endpoint table and unique open visits assemble a
finite physical shore catalogue without losing its original labels. -/
public theorem exists_boundaryOccurrenceHomeomorph_of_indexed_shore_fibers
    {M S : Type*} [TopologicalSpace M] [T2Space M] [Finite S] {A V : Set M}
    (L : S → I → ↥(MaterialCutOpen.boundary A)) (hL : ∀ s, Continuous (L s))
    (hLocal : ∀ x : ↥(closure A), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι))
    (hEnd : ∀ u : S × Bool, (materialShoreEndpointAt L u).val.project.val ∈ V)
    (hAway : ∀ s (t : I°), (L s (inUnit t)).val.project.val ∉ V)
    (hV : ∀ z : ↥(MaterialCutOpen.boundary A), z.val.project.val ∈ V →
      Nonempty (Bool ≃ {u : S × Bool // materialShoreEndpointAt L u = z}))
    (hOpen : ∀ z : ↥(MaterialCutOpen.boundary A), z.val.project.val ∉ V →
      ∃! st : S × I°, L st.1 (inUnit st.2) = z) :
    ∃ (k : ℕ) (index : Fin k ≃ S) (start : Fin k → Bool) (next : Equiv.Perm (Fin k))
      (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary A)),
      ∀ i t, H (slitBoundaryPoint next i t) = slitDirectedEdgePath L (index i,start i) t := by
  classical
  let : Fintype S := Fintype.ofFinite _
  let k := Fintype.card S
  let index : Fin k ≃ S := (Fintype.equivFin S).symm
  let ports : Fin k × Bool ≃ S × Bool := index.prodCongr (Equiv.refl Bool)
  let openLabels : Fin k × I° ≃ S × I° := index.prodCongr (Equiv.refl I°)
  let L₀ := L ∘ index
  have hEnd₀ (u : Fin k × Bool) : (materialShoreEndpoint L₀ u).val.project.val ∈ V := hEnd (ports u)
  have hV₀ (z : ↥(MaterialCutOpen.boundary A)) (hz : z.val.project.val ∈ V) :
      Nonempty (Bool ≃ {u : Fin k × Bool // materialShoreEndpoint L₀ u = z}) := by
    obtain ⟨e⟩ := hV z hz
    exact ⟨e.trans (Equiv.subtypeEquiv ports.symm (fun u ↦ by
      change materialShoreEndpointAt L u = z ↔ materialShoreEndpointAt L (ports (ports.symm u)) = z
      rw [ports.apply_symm_apply]))⟩
  have hOpen₀ (z : ↥(MaterialCutOpen.boundary A)) (hz : z.val.project.val ∉ V) :
      ∃! st : Fin k × I°, L₀ st.1 (inUnit st.2) = z := by
    obtain ⟨st,hs,hUnique⟩ := hOpen z hz
    have hEq (u : Fin k × I°) : L₀ u.1 (inUnit u.2) = L (openLabels u).1 (inUnit (openLabels u).2) := rfl
    refine ⟨openLabels.symm st,?_,?_⟩
    · change L₀ (openLabels.symm st).1 (inUnit (openLabels.symm st).2) = z
      rw [hEq,openLabels.apply_symm_apply]
      exact hs
    intro u hu
    apply openLabels.injective
    rw [openLabels.apply_symm_apply]
    exact hUnique (openLabels u) ((hEq u).symm.trans hu)
  obtain ⟨start,next,H,hRead⟩ := exists_boundaryOccurrenceHomeomorph_of_shore_fibers L₀
    (fun i ↦ hL (index i)) hLocal hEnd₀ (fun i t ↦ hAway (index i) t) hV₀ hOpen₀
  refine ⟨k,index,start,next,H,fun i t ↦ ?_⟩
  exact hRead i t

end LeanGeometry.Ilmanen1995
