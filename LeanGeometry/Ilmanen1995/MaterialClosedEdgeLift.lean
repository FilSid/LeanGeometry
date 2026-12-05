module

public import LeanGeometry.Ilmanen1995.MaterialSideLiftContinuity
public import Mathlib.Topology.UnitInterval

/-! # Extend a shore lift to both actual edge visits -/

namespace LeanGeometry.Ilmanen1995.MaterialCutOpen

open Filter Function Set Topology
open scoped Topology

local notation "I°" => Ioo (0 : ℝ) 1
local notation "I" => unitInterval

variable {M : Type*} [TopologicalSpace M] {A : Set M}

/-- Include the genuine open parameter interval into the closed one. -/
@[expose] public def openUnitParam (t : ↥I°) : I := ⟨t.val,Ioo_subset_Icc_self t.property⟩

private theorem openUnitParam_ne_zero (t : ↥I°) : openUnitParam t ≠ (0 : I) :=
  fun h ↦ t.property.1.ne' (congrArg Subtype.val h)

private theorem openUnitParam_ne_one (t : ↥I°) : openUnitParam t ≠ (1 : I) :=
  fun h ↦ t.property.2.ne (congrArg Subtype.val h)

/-- The incoming coordinate approaches the left endpoint from inside
the open edge. -/
public theorem tendsto_openUnitParam_val_zero :
    Tendsto (Subtype.val : ↥I° → ℝ) (comap openUnitParam (𝓝 (0 : I)))
      (𝓝[Ioi (0 : ℝ)] 0) := by
  have h : Tendsto openUnitParam (comap openUnitParam (𝓝 (0 : I))) (𝓝 0) :=
    map_comap_le
  exact tendsto_inf.mpr
    ⟨(continuous_subtype_val.continuousAt.tendsto (x := (0 : I))).comp h,
      tendsto_principal.mpr (Eventually.of_forall fun t ↦ t.property.1)⟩

/-- The outgoing coordinate approaches the right endpoint from inside
the open edge. -/
public theorem tendsto_openUnitParam_val_one :
    Tendsto (Subtype.val : ↥I° → ℝ) (comap openUnitParam (𝓝 (1 : I)))
      (𝓝[Iio (1 : ℝ)] 1) := by
  have h : Tendsto openUnitParam (comap openUnitParam (𝓝 (1 : I))) (𝓝 1) :=
    map_comap_le
  exact tendsto_inf.mpr
    ⟨(continuous_subtype_val.continuousAt.tendsto (x := (1 : I))).comp h,
      tendsto_principal.mpr (Eventually.of_forall fun t ↦ t.property.2)⟩

/-- A continuous lifted open edge whose two one-sided limits are prescribed
side germs extends continuously to the real closed parameter interval.
Both endpoint values survive as the specified cut-open points. -/
public theorem exists_closed_edge_lift
    (v : ↥I° → MaterialCutOpen A) (hv : Continuous v)
    (z₀ z₁ : MaterialCutOpen A)
    (h₀ : Tendsto v (comap openUnitParam (𝓝 (0 : I))) (𝓝 z₀))
    (h₁ : Tendsto v (comap openUnitParam (𝓝 (1 : I))) (𝓝 z₁)) :
    ∃ L : I → MaterialCutOpen A, Continuous L ∧ L 0 = z₀ ∧ L 1 = z₁ ∧
      ∀ t : ↥I°, L (openUnitParam t) = v t := by
  classical
  have hne : (0 : I) ≠ 1 := fun h ↦ zero_ne_one (congrArg Subtype.val h)
  let L (t : I) : MaterialCutOpen A :=
    if h0 : t = 0 then z₀ else if h1 : t = 1 then z₁ else
      v ⟨t.val,lt_of_le_of_ne t.property.1 (fun h ↦ h0 (Subtype.ext h.symm)),
        lt_of_le_of_ne t.property.2 (fun h ↦ h1 (Subtype.ext h))⟩
  have hL0 : L 0 = z₀ := by simp [L]
  have hL1 : L 1 = z₁ := by simp [L,hne.symm]
  have hLI (t : ↥I°) : L (openUnitParam t) = v t := by
    simp only [L,dite_eq_right (openUnitParam_ne_zero t),dite_eq_right (openUnitParam_ne_one t)]
    rfl
  have hParam (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) : ∃ u : ↥I°, openUnitParam u = t :=
    ⟨⟨t.val,lt_of_le_of_ne t.property.1 (fun h ↦ h0 (Subtype.ext h.symm)),
      lt_of_le_of_ne t.property.2 (fun h ↦ h1 (Subtype.ext h))⟩,rfl⟩
  have hEndpoint (s t : I) (hs : ∀ x : I, x ≠ s → x ≠ t → ∃ u, openUnitParam u = x)
      (hst : s ≠ t)
      (hLim : Tendsto v (comap openUnitParam (𝓝 s)) (𝓝 (L s))) : ContinuousAt L s := by
    apply tendsto_def.mpr
    intro W hW
    obtain ⟨V,hV,hVW⟩ := mem_comap.mp (hLim.eventually hW)
    have hAway : {t}ᶜ ∈ 𝓝 s := isClosed_singleton.isOpen_compl.mem_nhds hst
    refine mem_of_superset (inter_mem hV hAway) ?_
    rintro a ⟨haV,hat⟩
    change L a ∈ W
    by_cases h : a = s
    · rw [h]
      exact mem_of_mem_nhds hW
    · obtain ⟨u,hu⟩ := hs a h hat
      have huV : openUnitParam u ∈ V := hu.symm ▸ haV
      have hW' : v u ∈ W := hVW huV
      rw [← hu,hLI]
      exact hW'
  refine ⟨L,continuous_iff_continuousAt.mpr ?_,hL0,hL1,hLI⟩
  intro t
  by_cases ht0 : t = 0
  · subst t
    exact hEndpoint 0 1 hParam hne (hL0.symm ▸ h₀)
  by_cases ht1 : t = 1
  · subst t
    exact hEndpoint 1 0 (fun x hx1 hx0 ↦ hParam x hx0 hx1) hne.symm (hL1.symm ▸ h₁)
  obtain ⟨u,rfl⟩ := hParam t ht0 ht1
  have hInclusion : IsOpenEmbedding openUnitParam :=
    IsOpenEmbedding.inclusion Ioo_subset_Icc_self (isOpen_Ioo.preimage continuous_subtype_val)
  have hNh : map openUnitParam (𝓝 u) = 𝓝 (openUnitParam u) := hInclusion.map_nhds_eq u
  have hComp : L ∘ openUnitParam = v := funext hLI
  change Tendsto L (𝓝 (openUnitParam u)) (𝓝 (L (openUnitParam u)))
  rw [← hNh, tendsto_map'_iff, hComp, hLI]
  exact hv.continuousAt

/-- Extending a continuous shore keeps the true physical edge parameter
on the whole closed interval, including its two endpoint visits. -/
public theorem exists_closed_edge_lift_with_projection
    (path : I → M) (v : ↥I° → MaterialCutOpen A) (hv : Continuous v)
    (z₀ z₁ : MaterialCutOpen A)
    (h₀ : Tendsto v (comap openUnitParam (𝓝 (0 : I))) (𝓝 z₀))
    (h₁ : Tendsto v (comap openUnitParam (𝓝 (1 : I))) (𝓝 z₁))
    (hp₀ : z₀.project.val = path 0) (hp₁ : z₁.project.val = path 1)
    (hp : ∀ t : ↥I°, (v t).project.val = path (openUnitParam t)) :
    ∃ L : I → MaterialCutOpen A, Continuous L ∧ L 0 = z₀ ∧ L 1 = z₁ ∧
      (∀ t : ↥I°, L (openUnitParam t) = v t) ∧ ∀ t, (L t).project.val = path t := by
  obtain ⟨L,hL,hL₀,hL₁,hLi⟩ := exists_closed_edge_lift v hv z₀ z₁ h₀ h₁
  refine ⟨L,hL,hL₀,hL₁,hLi,?_⟩
  intro t
  by_cases ht0 : t = 0
  · exact ht0.symm ▸ (hL₀.symm ▸ hp₀)
  by_cases ht1 : t = 1
  · exact ht1.symm ▸ (hL₁.symm ▸ hp₁)
  let u : ↥I° := ⟨t.val,lt_of_le_of_ne t.property.1 (fun h ↦ ht0 (Subtype.ext h.symm)),
    lt_of_le_of_ne t.property.2 (fun h ↦ ht1 (Subtype.ext h))⟩
  exact (hLi u).symm ▸ hp u

end LeanGeometry.Ilmanen1995.MaterialCutOpen
