module

public import LeanGeometry.Ilmanen1995.MaterialBoundaryEndpointPairing
public import LeanGeometry.Ilmanen1995.MaterialClosedEdgeLift

/-! # Extend lifted material shores to their actual endpoint visits -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped Topology

local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1

/-- An open parameter measured outwards from the named port of a shore.
The initial port keeps the parameter and the terminal port reflects it. -/
@[expose] public def materialShoreOutgoingParam (b : Bool) (t : ↥I°) : ↥I° :=
  if b then ⟨1 - t.val, sub_pos.mpr t.property.2, sub_lt_self _ t.property.1⟩ else t

/-- The outgoing parameter at the initial port is the original one. -/
@[simp] public theorem materialShoreOutgoingParam_false (t : ↥I°) :
    materialShoreOutgoingParam false t = t := rfl

/-- The real coordinate of the outgoing parameter at the terminal port. -/
@[simp] public theorem materialShoreOutgoingParam_true_val (t : ↥I°) :
    (materialShoreOutgoingParam true t).val = 1 - t.val := rfl

/-- The outgoing reparametrization for a port is its own inverse. -/
@[simp] public theorem materialShoreOutgoingParam_apply_apply (b : Bool) (t : ↥I°) :
    materialShoreOutgoingParam b (materialShoreOutgoingParam b t) = t := by
  cases b
  · rfl
  · apply Subtype.ext
    simp

/-- The outgoing coordinate at the terminal port reads as reflection of
the genuine closed unit-interval parameter. -/
@[simp] public theorem openUnitParam_materialShoreOutgoingParam_true (t : ↥I°) :
    MaterialCutOpen.openUnitParam (materialShoreOutgoingParam true t) =
      unitInterval.symm (MaterialCutOpen.openUnitParam t) := by
  apply Subtype.ext
  rw [unitInterval.coe_symm_eq]
  rfl

private theorem comap_openUnitParam_nhds_eq (s : I) :
    comap MaterialCutOpen.openUnitParam (𝓝 s) =
      comap (Subtype.val : ↥I° → ℝ) (𝓝 s.val) := by
  rcases s with ⟨r, hr⟩
  rw [nhds_subtype_eq_comap, comap_comap]
  rfl

private theorem tendsto_materialShoreOutgoingParam_true :
    Tendsto (materialShoreOutgoingParam true)
      (comap MaterialCutOpen.openUnitParam (𝓝 (1 : I)))
      (comap (Subtype.val : ↥I° → ℝ) (𝓝 (0 : ℝ))) := by
  rw [comap_openUnitParam_nhds_eq, tendsto_comap_iff]
  have hArg : Tendsto (Subtype.val : ↥I° → ℝ)
      (comap (Subtype.val : ↥I° → ℝ) (𝓝 (1 : ℝ))) (𝓝 (1 : ℝ)) :=
    map_comap_le
  have hR : Continuous (fun r : ℝ ↦ 1 - r) := continuous_const.sub continuous_id
  have h := (hR.continuousAt (x := (1 : ℝ)).tendsto).comp hArg
  simpa only [Function.comp_def, materialShoreOutgoingParam_true_val, sub_self, Set.Icc.coe_one] using h

/-- The outgoing endpoint filter contains actual open-edge parameters
arbitrarily close to zero. -/
public theorem materialShoreOutgoingFilter_neBot :
    NeBot (comap (Subtype.val : ↥I° → ℝ) (𝓝 (0 : ℝ))) := by
  rw [comap_neBot_iff_frequently, ← mem_closure_iff_frequently, Subtype.range_val,
    closure_Ioo zero_ne_one]
  exact ⟨le_rfl, zero_le_one⟩

variable {M : Type*} [TopologicalSpace M] {A : Set M} {S : Type}

/-- Continuous lifted open shores with actual outgoing limits extend to
continuous closed shores in the cut-open boundary. The prescribed corners
and all open parameter values are retained. -/
public theorem exists_closed_materialShoreLifts
    (v : S → ↥I° → MaterialCutOpen A) (hv : ∀ s, Continuous (v s))
    (hBoundary : ∀ s t, v s t ∈ MaterialCutOpen.boundary A)
    (corner : S × Bool → ↥(MaterialCutOpen.boundary A))
    (hLimit : ∀ p : S × Bool,
      Tendsto (fun t ↦ v p.1 (materialShoreOutgoingParam p.2 t))
        (comap (Subtype.val : ↥I° → ℝ) (𝓝 (0 : ℝ))) (𝓝 (corner p).val)) :
    ∃ L : S → I → ↥(MaterialCutOpen.boundary A),
      (∀ s, Continuous (L s)) ∧
      (∀ p, materialShoreEndpoint L p = corner p) ∧
      ∀ s t, (L s (MaterialCutOpen.openUnitParam t)).val = v s t := by
  classical
  have hEach (s : S) : ∃ L : I → ↥(MaterialCutOpen.boundary A), Continuous L ∧
      L 0 = corner (s, false) ∧ L 1 = corner (s, true) ∧
      ∀ t, (L (MaterialCutOpen.openUnitParam t)).val = v s t := by
    have h₀ : Tendsto (v s) (comap MaterialCutOpen.openUnitParam (𝓝 (0 : I)))
        (𝓝 (corner (s, false)).val) := by
      rw [comap_openUnitParam_nhds_eq]
      exact hLimit (s, false)
    have h₁ : Tendsto (v s) (comap MaterialCutOpen.openUnitParam (𝓝 (1 : I)))
        (𝓝 (corner (s, true)).val) := by
      have h := (hLimit (s, true)).comp tendsto_materialShoreOutgoingParam_true
      simpa only [Function.comp_def, materialShoreOutgoingParam_apply_apply] using h
    obtain ⟨L, hLC, hL0, hL1, hLi⟩ := MaterialCutOpen.exists_closed_edge_lift
      (v s) (hv s) (corner (s, false)).val (corner (s, true)).val h₀ h₁
    have hB (t : I) : L t ∈ MaterialCutOpen.boundary A := by
      by_cases h0 : t = 0
      · rw [h0, hL0]
        exact (corner (s, false)).property
      by_cases h1 : t = 1
      · rw [h1, hL1]
        exact (corner (s, true)).property
      let u : ↥I° := ⟨t.val, lt_of_le_of_ne t.property.1 (fun h ↦ h0 (Subtype.ext h.symm)),
        lt_of_le_of_ne t.property.2 (fun h ↦ h1 (Subtype.ext h))⟩
      change L (MaterialCutOpen.openUnitParam u) ∈ MaterialCutOpen.boundary A
      rw [hLi]
      exact hBoundary s u
    exact ⟨fun t ↦ ⟨L t, hB t⟩, hLC.subtype_mk hB, Subtype.ext hL0, Subtype.ext hL1, hLi⟩
  choose L hLC hL0 hL1 hLi using hEach
  refine ⟨L, hLC, ?_, hLi⟩
  rintro ⟨s, b⟩
  cases b
  · exact hL0 s
  · exact hL1 s

end LeanGeometry.Ilmanen1995
