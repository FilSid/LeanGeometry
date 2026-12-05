module

public import LeanGeometry.Ilmanen1995.FiniteIntervalComponentPeriods

/-! # Closed piece phases of an actual finite interval presentation -/

namespace LeanGeometry.Ilmanen1995

open Set Function Topology

local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [Finite E] {V : Set X}

/-- From an actual interval presentation obtain exact once-around phase
readouts including both closed endpoints of each original parametrized piece. -/
public theorem exists_piecewise_periodic_component_traces_of_interval_fibers
    (γ : E → I → X) (hC : ∀ e, Continuous (γ e))
    (hEndAt : ∀ d : E × Bool, γ d.1 (if d.2 then 1 else 0) ∈ V)
    (hAway : ∀ e (t : I°), γ e (MaterialCutOpen.openUnitParam t) ∉ V)
    (hVertex : ∀ x ∈ V, Nonempty (Bool ≃ {d : E × Bool // γ d.1 (if d.2 then 1 else 0) = x}))
    (hOpen : ∀ x ∉ V, ∃! et : E × I°, γ et.1 (MaterialCutOpen.openUnitParam et.2) = x) :
    ∃ (path : ConnectedComponents X → ℝ → X) (N : ConnectedComponents X → ℕ)
      (edge : ∀ i, Fin (N i) → E) (start : E → Bool),
      ∀ i, 0 < N i ∧ Continuous (path i) ∧ Periodic (path i) (N i : ℝ) ∧
        InjOn (path i) (Ioc 0 (N i : ℝ)) ∧ path i '' Ioc 0 (N i : ℝ) = ConnectedComponents.mk ⁻¹' {i} ∧
        ∀ k (t : I), path i ((k.val : ℝ) + t.val) = slitDirectedEdgePath γ (edge i k,start (edge i k)) t := by
  classical
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := discreteTopology_bot _
  obtain ⟨start, next, H, hH⟩ := exists_intervalOccurrenceHomeomorph_of_fibers γ hC hEndAt hAway hVertex hOpen
  have hEach (i : ConnectedComponents X) : ∃ (path : ℝ → X) (n : ℕ) (e : Fin n → E),
      0 < n ∧ Continuous path ∧ Periodic path (n : ℝ) ∧
      InjOn path (Ioc 0 (n : ℝ)) ∧ path '' Ioc 0 (n : ℝ) = ConnectedComponents.mk ⁻¹' {i} ∧
      ∀ k (t : I), path ((k.val : ℝ) + t.val) = slitDirectedEdgePath γ (e k,start (e k)) t := by
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe i
    let z := H.symm x
    let c := slitBoundaryCycle next z
    obtain ⟨n, hn, e, K, _, hK⟩ := exists_slitBoundary_cycle_homeomorph_addCircle next c
    let : Fact (0 < (n : ℝ)) := ⟨by exact_mod_cast hn⟩
    let trace (t : ℝ) := H (K.symm (t : AddCircle (n : ℝ))).val
    have hRaw : Function.Periodic (fun t : ℝ ↦ (t : AddCircle (n : ℝ))) (n : ℝ) := by
      intro t
      change ((t + (n : ℝ) : ℝ) : AddCircle (n : ℝ)) = (t : AddCircle (n : ℝ))
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    refine ⟨trace, n, fun s ↦ (e s).val, hn, H.continuous.comp
      (continuous_subtype_val.comp (K.symm.continuous.comp (AddCircle.continuous_mk' _))),
      fun t ↦ congrArg (fun u ↦ H (K.symm u).val) (hRaw t), ?_, ?_, ?_⟩
    · intro s hs t ht he
      apply (AddCircle.coe_eq_coe_iff_of_mem_Ioc (a := (0 : ℝ)) (p := (n : ℝ))
        (by simpa only [zero_add] using hs) (by simpa only [zero_add] using ht)).mp
      exact K.symm.injective (Subtype.ext (H.injective he))
    · have hCC : H '' connectedComponent z = connectedComponent x := by
        have h := H.image_connectedComponentIn (s := univ) (x := z) (mem_univ z)
        simpa only [connectedComponentIn_univ, image_univ, H.surjective.range_eq, z,
          H.apply_symm_apply] using h
      have hf : ConnectedComponents.mk ⁻¹' {i} = connectedComponent x := by
        change ConnectedComponents.mk _ = i at hx
        rw [← hx, connectedComponents_preimage_singleton]
      rw [hf, ← hCC, slitBoundary_connectedComponent_eq_cycle_fiber]
      ext u
      constructor
      · rintro ⟨t, _, rfl⟩
        exact ⟨(K.symm (t : AddCircle (n : ℝ))).val, (K.symm _).property, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨t, ht, he⟩ := AddCircle.eq_coe_Ioc (K ⟨w, hw⟩)
        exact ⟨t, ht, congrArg (fun u ↦ H (K.symm u).val) he |>.trans
          (congrArg (fun z ↦ H z.val) (K.symm_apply_apply ⟨w, hw⟩))⟩
    · intro k t
      let u : {x : SlitBoundaryOccurrence next // slitBoundaryCycle next x = c} :=
        ⟨slitBoundaryPoint next (e k).val t,(e k).property⟩
      have hu := hK k t
      change K u = _ at hu
      change H (K.symm (((k.val : ℝ) + t.val : ℝ) : AddCircle (n : ℝ))).val = _
      rw [← hu,K.symm_apply_apply]
      exact hH (e k).val t
  choose path N edge h using hEach
  exact ⟨path,N,edge,start,h⟩


end LeanGeometry.Ilmanen1995
