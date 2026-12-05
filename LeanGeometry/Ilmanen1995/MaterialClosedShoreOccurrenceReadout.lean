module

public import LeanGeometry.Ilmanen1995.MaterialBoundaryExactEndpointTable
public import LeanGeometry.Ilmanen1995.MaterialBoundaryOpenEdgeCatalog
public import LeanGeometry.Ilmanen1995.MaterialClosedEdgeLift

/-! # Recover normalized closed shore lifts and their fibers -/

namespace LeanGeometry.Ilmanen1995

open Function Set

local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1
local notation "inUnit" => MaterialCutOpen.openUnitParam

variable {M S : Type*} [TopologicalSpace M] {A V : Set M} {count : ℕ}

/-- Evaluation of an endpoint flag on the original indexed catalogue,
before choosing its finite enumeration. -/
@[expose] public def materialShoreEndpointAt
    (L : S → I → ↥(MaterialCutOpen.boundary A)) (u : S × Bool) :=
  L u.1 (if u.2 then 1 else 0)

/-- The unlabeled direction of a physical shore is read by undoing the
orientation of that occurrence in the supplied actual boundary. -/
@[expose] public noncomputable def materialClosedShoreLiftOfOccurrence
    (index : Fin count ≃ S) (start : Fin count → Bool) (next : Equiv.Perm (Fin count))
    (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary A)) (s : S) (t : I) :
    ↥(MaterialCutOpen.boundary A) :=
  H (slitBoundaryPoint next (index.symm s) (if start (index.symm s) then unitInterval.symm t else t))

/-- The recovered interval is a closed continuous lift. -/
public theorem continuous_materialClosedShoreLiftOfOccurrence
    (index : Fin count ≃ S) (start : Fin count → Bool) (next : Equiv.Perm (Fin count))
    (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary A)) (s : S) :
    Continuous (materialClosedShoreLiftOfOccurrence index start next H s) := by
  have h : Continuous (fun t : I ↦ if start (index.symm s) then unitInterval.symm t else t) := by
    cases hs : start (index.symm s)
    · simpa [hs,Function.id_def] using (continuous_id : Continuous (id : I → I))
    · simpa [hs] using unitInterval.continuous_symm
  exact H.continuous.comp ((continuous_slitBoundaryPoint next (index.symm s)).comp h)

/-- Reinstating the occurrence direction recovers the given homeomorphism
along the entire interval, including each endpoint. -/
public theorem materialClosedShoreLiftOfOccurrence_oriented
    (index : Fin count ≃ S) (start : Fin count → Bool) (next : Equiv.Perm (Fin count))
    (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary A))
    (d : Fin count) (t : I) :
    slitDirectedEdgePath (materialClosedShoreLiftOfOccurrence index start next H) (index d,start d) t =
      H (slitBoundaryPoint next d t) := by
  cases hd : start d <;> simp [slitDirectedEdgePath,materialClosedShoreLiftOfOccurrence,hd]

private def reversedOpenParam (b : Bool) (t : I°) : I° :=
  if b then ⟨1 - t.val, sub_pos.mpr t.property.2, sub_lt_self _ t.property.1⟩ else t

private theorem reversedOpenParam_involutive (b : Bool) : Involutive (reversedOpenParam b) := by
  intro t
  cases b
  · rfl
  · exact Subtype.ext (sub_sub_cancel _ _)

private theorem reversedOpenParam_intoUnit (b : Bool) (t : I°) :
    inUnit (reversedOpenParam b t) = if b then unitInterval.symm (inUnit t) else inUnit t := by
  cases b <;> rfl

/-- A material occurrence with the literal physical readout determines
its normalized closed lifts, unique open visits, and exact pairs of
endpoint flags at each actual corner. -/
public theorem materialClosedShoreLiftOfOccurrence_fibers
    (index : Fin count ≃ S) (start : Fin count → Bool) (next : Equiv.Perm (Fin count))
    (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary A)) (path : S → I → M)
    (hRead : ∀ d t, (H (slitBoundaryPoint next d t)).val.project.val = slitDirectedEdgePath path (index d,start d) t)
    (hEnd : ∀ s, path s 0 ∈ V ∧ path s 1 ∈ V)
    (hOpen : ∀ s (t : I°), path s (inUnit t) ∉ V) :
    let L := materialClosedShoreLiftOfOccurrence index start next H
    (∀ s t, (L s t).val.project.val = path s t) ∧
    (∀ u : S × Bool, (materialShoreEndpointAt L u).val.project.val ∈ V) ∧
    (∀ s (t : I°), (L s (inUnit t)).val.project.val ∉ V) ∧
    (∀ z : ↥(MaterialCutOpen.boundary A), z.val.project.val ∉ V →
      ∃! st : S × I°, L st.1 (inUnit st.2) = z) ∧
    ∀ z : ↥(MaterialCutOpen.boundary A), z.val.project.val ∈ V →
      Nonempty (Bool ≃ {u : S × Bool // materialShoreEndpointAt L u = z}) := by
  intro L
  classical
  have hL (s : S) (t : I) : (L s t).val.project.val = path s t := by
    dsimp only [L,materialClosedShoreLiftOfOccurrence]
    rw [hRead]
    cases start (index.symm s) <;> simp [slitDirectedEdgePath]
  have hRepr (z : ↥(MaterialCutOpen.boundary A)) : ∃ s t, L s t = z := by
    obtain ⟨⟨d,t⟩,ht⟩ := Quotient.exists_rep (H.symm z)
    change slitBoundaryPoint next d t = H.symm z at ht
    refine ⟨index d, if start d then unitInterval.symm t else t,?_⟩
    dsimp only [L,materialClosedShoreLiftOfOccurrence,index.symm_apply_apply]
    cases hd : start d <;> simp [hd,ht]
  have hEnds (u : S × Bool) : (materialShoreEndpointAt L u).val.project.val ∈ V := by
    rcases u with ⟨s,b⟩
    cases b
    · simpa [materialShoreEndpointAt,hL] using (hEnd s).1
    · simpa [materialShoreEndpointAt,hL] using (hEnd s).2
  have hInterior (s : S) (t : I°) : (L s (inUnit t)).val.project.val ∉ V := by rw [hL]; exact hOpen s t
  refine ⟨hL,hEnds,hInterior,?_,?_⟩
  · intro z hz
    obtain ⟨s,t,ht⟩ := hRepr z
    have ht₀ : t ≠ 0 := fun e ↦ hz (ht ▸ e.symm ▸ hEnds (s,false))
    have ht₁ : t ≠ 1 := fun e ↦ hz (ht ▸ e.symm ▸ hEnds (s,true))
    let t' : I° := ⟨t.val,⟨lt_of_le_of_ne t.property.1 (fun e ↦ ht₀ (Subtype.ext e.symm)),
      lt_of_le_of_ne t.property.2 (fun e ↦ ht₁ (Subtype.ext e))⟩⟩
    refine ⟨(s,t'),ht,?_⟩
    rintro ⟨d,u⟩ hu
    have he : L d (inUnit u) = L s (inUnit t') := hu.trans ht.symm
    have hEval (a : S) (v : I°) : L a (inUnit v) = H (slitBoundaryPoint next (index.symm a)
        (inUnit (reversedOpenParam (start (index.symm a)) v))) := by
      rw [reversedOpenParam_intoUnit]
      rfl
    rw [hEval,hEval] at he
    obtain ⟨hLabel,hParam⟩ := (slitBoundaryPoint_interior_eq_iff next _ _ _ _).mp (H.injective he)
    have hd : d = s := index.symm.injective hLabel
    subst d
    exact Prod.ext rfl ((reversedOpenParam_involutive _).injective hParam)
  · intro z hz
    obtain ⟨s,t,ht⟩ := hRepr z
    have hIsEnd : t = 0 ∨ t = 1 := by
      by_contra! h
      let t' : I° := ⟨t.val,⟨lt_of_le_of_ne t.property.1 (fun e ↦ h.1 (Subtype.ext e.symm)),
        lt_of_le_of_ne t.property.2 (fun e ↦ h.2 (Subtype.ext e))⟩⟩
      exact hInterior s t' (ht.symm ▸ hz)
    obtain ⟨b,hb⟩ : ∃ b : Bool, materialShoreEndpointAt L (s,b) = z := by
      rcases hIsEnd with rfl | rfl
      · exact ⟨false,ht⟩
      · exact ⟨true,ht⟩
    let lift := L ∘ index
    have hExact := fun d t ↦ (materialClosedShoreLiftOfOccurrence_oriented index start next H d t).symm
    have hTo : materialShoreEndpoint lift (index.symm s,b) = z := by
      simpa only [materialShoreEndpoint,materialShoreEndpointAt,lift,Function.comp_apply,index.apply_symm_apply] using hb
    obtain ⟨e⟩ := materialShoreEndpoint_two_ports_of_occurrenceHomeomorph lift start next H hExact (index.symm s,b)
    let ports : Fin count × Bool ≃ S × Bool := index.prodCongr (Equiv.refl Bool)
    have hPred (p : Fin count × Bool) :
        materialShoreEndpoint lift p = materialShoreEndpoint lift (index.symm s,b) ↔
          materialShoreEndpointAt L (ports p) = z := by rw [hTo]; rfl
    exact ⟨e.trans (Equiv.subtypeEquiv ports hPred)⟩

namespace MaterialIntervalSubdivision

variable {J : Type*} {Γ : J → ℝ → M} {marks : Set M} {n : J → ℕ}
  {p : ∀ i, Fin (n i+1) → ℝ} (data : MaterialIntervalSubdivision Γ marks n p)

include data in
/-- The full physical subdivision itself supplies the vertex and open
conditions of the normalized closed shore readout. -/
public theorem materialClosedShoreLiftOfOccurrence_on_subdivision
    (edge : S → Σ i, Fin (n i)) (index : Fin count ≃ S) (start : Fin count → Bool)
    (next : Equiv.Perm (Fin count)) (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary A))
    (hRead : ∀ i t, (H (slitBoundaryPoint next i t)).val.project.val =
      slitDirectedEdgePath (materialSlitEdgePath Γ p) (edge (index i), start i) t) :
    let L := materialClosedShoreLiftOfOccurrence index start next H
    let W := periodicGraphVertices Γ p
    (∀ s, Continuous (L s)) ∧
    (∀ s t, (L s t).val.project.val = periodicGraphEdgePath Γ p (edge s) t.val) ∧
    (∀ z : ↥(MaterialCutOpen.boundary A), z.val.project.val ∉ W →
      ∃! st : S × I°, L st.1 (inUnit st.2) = z) ∧
    ∀ z : ↥(MaterialCutOpen.boundary A), z.val.project.val ∈ W →
      Nonempty (Bool ≃ {u : S × Bool // materialShoreEndpointAt L u = z}) := by
  intro L W
  let path (s : S) := materialSlitEdgePath Γ p (edge s)
  have hEnd (s : S) : path s 0 ∈ W ∧ path s 1 ∈ W := by
    change periodicGraphEdgePath Γ p (edge s) 0 ∈ W ∧ periodicGraphEdgePath Γ p (edge s) 1 ∈ W
    exact ⟨(data.ends (edge s)).1.symm ▸ mem_range_self (edge s,false),
      (data.ends (edge s)).2.symm ▸ mem_range_self (edge s,true)⟩
  have hOpen (s : S) (t : I°) : path s (inUnit t) ∉ W :=
    disjoint_left.mp (data.openEdge_disjoint_vertices (edge s))
      ((data.interior (edge s)) ▸ mem_image_of_mem _ t.property)
  have hRead' (i : Fin count) (t : I) : (H (slitBoundaryPoint next i t)).val.project.val =
      slitDirectedEdgePath path (index i,start i) t := hRead i t
  obtain ⟨hL,_,_,hUnique,hCorner⟩ :=
    materialClosedShoreLiftOfOccurrence_fibers index start next H path hRead' hEnd hOpen
  exact ⟨continuous_materialClosedShoreLiftOfOccurrence index start next H,hL,hUnique,hCorner⟩

end MaterialIntervalSubdivision

end LeanGeometry.Ilmanen1995
