module

public import LeanGeometry.Ilmanen1995.MaterialBoundaryShoreExtensions
public import LeanGeometry.Ilmanen1995.MaterialGeneratedBoundaryOccurrence

/-! # From the actual open shore catalogue to the boundary occurrences -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped Topology

local notation "I°" => Ioo (0 : ℝ) 1
local notation "N₀" => comap (Subtype.val : I° → ℝ) (𝓝 (0 : ℝ))

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [Finite S] {A V : Set M}

/-- Actual open shores with a complete two-port limit table assemble into
the occurrence boundary. The finite enumeration has the same labels as the
original shore catalogue, even if the catalogue lives in a larger universe. -/
public theorem exists_boundaryOccurrenceHomeomorph_of_open_shore_fibers
    (v : S → I° → MaterialCutOpen A) (hv : ∀ s, Continuous (v s))
    (hBoundary : ∀ s t, v s t ∈ MaterialCutOpen.boundary A)
    (hLocal : ∀ x : ↥(closure A), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι))
    (hAway : ∀ s t, (v s t).project.val ∉ V)
    (hLimits : ∀ u : S × Bool, ∃ z : ↥(MaterialCutOpen.boundary A), z.val.project.val ∈ V ∧
      Tendsto (fun t ↦ v u.1 (materialShoreOutgoingParam u.2 t)) N₀ (𝓝 z.val))
    (hCorner : ∀ z : ↥(MaterialCutOpen.boundary A), z.val.project.val ∈ V →
      Nonempty (Bool ≃ {u : S × Bool //
        Tendsto (fun t ↦ v u.1 (materialShoreOutgoingParam u.2 t)) N₀ (𝓝 z.val)}))
    (hOpen : ∀ z : ↥(MaterialCutOpen.boundary A), z.val.project.val ∉ V →
      ∃! st : S × I°, v st.1 st.2 = z.val) :
    ∃ (corner : S × Bool → ↥(MaterialCutOpen.boundary A)) (count : ℕ) (index : Fin count ≃ S)
      (start : Fin count → Bool) (next : Equiv.Perm (Fin count))
      (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary A)),
      (∀ u : S × Bool, Tendsto (fun t ↦ v u.1 (materialShoreOutgoingParam u.2 t)) N₀ (𝓝 (corner u).val)) ∧
      (∀ i, H (slitBoundaryPoint next i 0) = corner (index i, start i)) ∧
      (∀ i, H (slitBoundaryPoint next i 1) = corner (index i, !start i)) ∧
      ∀ i (t : I°), (H (slitBoundaryPoint next i (MaterialCutOpen.openUnitParam t))).val =
        v (index i) (materialShoreOutgoingParam (start i) t) := by
  classical
  choose corner hVertex hLimit using hLimits
  let : NeBot N₀ := materialShoreOutgoingFilter_neBot
  let : T2Space (MaterialCutOpen A) := MaterialCutOpen.t2Space
  let : Fintype S := Fintype.ofFinite _
  let count := Fintype.card S
  let index : Fin count ≃ S := (Fintype.equivFin S).symm
  let port := index.prodCongr (Equiv.refl Bool)
  obtain ⟨L, hL, hEnd, hLopen⟩ := exists_closed_materialShoreLifts (v ∘ index)
    (fun i ↦ hv (index i)) (fun i ↦ hBoundary (index i)) (corner ∘ port) (fun u ↦ hLimit (port u))
  have hEnds (u : Fin count × Bool) : (materialShoreEndpoint L u).val.project.val ∈ V := by
    rw [hEnd]
    exact hVertex (port u)
  have hLaway (i : Fin count) (t : I°) : (L i (MaterialCutOpen.openUnitParam t)).val.project.val ∉ V := by
    rw [hLopen]
    exact hAway (index i) t
  have hCornerL (z : ↥(MaterialCutOpen.boundary A)) (hz : z.val.project.val ∈ V) :
      Nonempty (Bool ≃ {u // materialShoreEndpoint L u = z}) := by
    obtain ⟨e⟩ := hCorner z hz
    refine ⟨e.trans (Equiv.subtypeEquiv port.symm (fun u ↦ ?_))⟩
    rw [hEnd, Function.comp_apply, port.apply_symm_apply]
    exact ⟨fun hu ↦ Subtype.ext (tendsto_nhds_unique (hLimit u) hu), fun he ↦ he ▸ hLimit u⟩
  have hOpenL (z : ↥(MaterialCutOpen.boundary A)) (hz : z.val.project.val ∉ V) :
      ∃! st : Fin count × I°, L st.1 (MaterialCutOpen.openUnitParam st.2) = z := by
    obtain ⟨st, hst, hU⟩ := hOpen z hz
    let read := index.prodCongr (Equiv.refl I°)
    have hW (w : Fin count × I°) :
        (L w.1 (MaterialCutOpen.openUnitParam w.2)).val = v (read w).1 (read w).2 := hLopen _ _
    refine ⟨read.symm st, Subtype.ext ?_, fun w hw ↦ read.injective ?_⟩
    · rw [hW, read.apply_symm_apply, hst]
    · rw [read.apply_symm_apply]
      exact hU (read w) ((hW _).symm.trans (congrArg Subtype.val hw))
  obtain ⟨start, next, H, hRead⟩ := exists_boundaryOccurrenceHomeomorph_of_shore_fibers L hL hLocal
    hEnds hLaway hCornerL hOpenL
  refine ⟨corner, count, index, start, next, H, hLimit, fun i ↦ ?_, fun i ↦ ?_, fun i t ↦ ?_⟩
  · rw [hRead, show corner (index i, start i) = _ from (hEnd (i, start i)).symm]
    cases start i <;> simp [slitDirectedEdgePath, materialShoreEndpoint]
  · rw [hRead, show corner (index i, !start i) = _ from (hEnd (i, !start i)).symm]
    cases start i <;> simp [slitDirectedEdgePath, materialShoreEndpoint]
  · rw [hRead]
    change (L i (if start i then unitInterval.symm (MaterialCutOpen.openUnitParam t) else
      MaterialCutOpen.openUnitParam t)).val = _
    cases hs : start i
    · simpa [hs] using hLopen i t
    · simpa [hs] using hLopen i (materialShoreOutgoingParam true t)

end LeanGeometry.Ilmanen1995
