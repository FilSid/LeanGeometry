module

public import LeanGeometry.Ilmanen1995.MaterialBoundaryOrientation
public import LeanGeometry.Ilmanen1995.SlitBoundaryCircle
import LeanGeometry.Ilmanen1995.FiniteIntervalEndpointPairing
public import LeanGeometry.Ilmanen1995.MaterialBoundaryShoreExtensions
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Periodic parametrizations of spaces covered by closed arcs -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology

local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [Finite E] {V : Set X}

private def intervalEndpoint (γ : E → I → X) (d : E × Bool) :=
  γ d.1 (if d.2 then 1 else 0)

section Homeomorphism

variable [TopologicalSpace E] [DiscreteTopology E]

/-- Glue actual closed intervals by their endpoint fibers. Each point of
the vertex set has two ports, while each remaining point has a unique
open parameter. The direction and successor are constructed from the
physical endpoint involution. -/
public theorem exists_intervalOccurrenceHomeomorph_of_fibers
    (γ : E → I → X) (hC : ∀ e, Continuous (γ e))
    (hEndAt : ∀ d : E × Bool, γ d.1 (if d.2 then 1 else 0) ∈ V)
    (hAway : ∀ e (t : I°), γ e (MaterialCutOpen.openUnitParam t) ∉ V)
    (hVertex : ∀ x ∈ V, Nonempty (Bool ≃ {d : E × Bool // γ d.1 (if d.2 then 1 else 0) = x}))
    (hOpen : ∀ x ∉ V, ∃! et : E × I°, γ et.1 (MaterialCutOpen.openUnitParam et.2) = x) :
    ∃ (start : E → Bool) (next : Equiv.Perm E) (H : SlitBoundaryOccurrence next ≃ₜ X),
      ∀ e t, H (slitBoundaryPoint next e t) = slitDirectedEdgePath γ (e, start e) t := by
  classical
  obtain ⟨pair, hInv, hFree, hPair⟩ := exists_endpoint_pairing_of_bool_fibers (intervalEndpoint γ)
    (fun d ↦ hVertex _ (hEndAt d))
  obtain ⟨start, next, hNext, hPrev⟩ := exists_materialBoundaryOrientation_of_portPairing pair hInv hFree
  let dir (e : E) := slitDirectedEdgePath γ (e, start e)
  have hZero (e : E) : dir e 0 = intervalEndpoint γ (e, start e) := by
    cases he : start e <;> simp [dir, slitDirectedEdgePath, intervalEndpoint, he]
  have hOne (e : E) : dir e 1 = intervalEndpoint γ (e, !start e) := by
    cases he : start e <;> simp [dir, slitDirectedEdgePath, intervalEndpoint, he]
  have hOpenDir (e : E) (t : I°) : dir e (MaterialCutOpen.openUnitParam t) =
      γ e (MaterialCutOpen.openUnitParam (materialShoreOutgoingParam (start e) t)) := by
    cases he : start e <;> simp [dir, slitDirectedEdgePath, he]
  have hJoin (e : E) : dir e 1 = dir (next e) 0 := by
    rw [hOne, hZero]
    exact ((hPair _ _).mpr (Or.inr (hNext e).symm)).symm
  have hInjZero {e f : E} (h : dir e 0 = dir f 0) : e = f := by
    rw [hZero, hZero] at h
    rcases (hPair (e, start e) (f, start f)).mp h.symm with h | h
    · exact (congrArg Prod.fst h).symm
    · rw [hPrev] at h
      have he : f = next.symm e := congrArg Prod.fst h
      subst f
      exact ((Bool.not_eq_self _).mp (congrArg Prod.snd h).symm).elim
  have hStartAt (e : E) : dir e 0 ∈ V := hZero e ▸ hEndAt (e, start e)
  have hAwayDir (e : E) (t : I°) : dir e (MaterialCutOpen.openUnitParam t) ∉ V :=
    (hOpenDir e t).symm ▸ hAway e (materialShoreOutgoingParam (start e) t)
  have hVExists (x : X) (hx : x ∈ V) : ∃ e, dir e 0 = x := by
    obtain ⟨enum⟩ := hVertex x hx
    obtain ⟨⟨e, b⟩, he⟩ := enum false
    by_cases hb : b = start e
    · exact ⟨e, (hZero e).trans (by simpa only [intervalEndpoint, hb] using he)⟩
    · have hb' : b = !start e := (Bool.not_eq.mpr (Ne.symm hb)).symm
      exact ⟨next e, (hJoin e).symm.trans ((hOne e).trans (by
        simpa only [intervalEndpoint, hb'] using he))⟩
  have hOpenUnique (x : X) (hx : x ∉ V) :
      ∃! et : E × I°, dir et.1 (MaterialCutOpen.openUnitParam et.2) = x := by
    obtain ⟨⟨e,t⟩, he, hUnique⟩ := hOpen x hx
    let rt := materialShoreOutgoingParam (start e) t
    refine ⟨(e, rt), ?_, ?_⟩
    · change dir e (MaterialCutOpen.openUnitParam rt) = x
      rw [hOpenDir, show materialShoreOutgoingParam (start e) rt = t from
        materialShoreOutgoingParam_apply_apply _ _]
      exact he
    · rintro ⟨f,u⟩ hu
      have hp := hUnique (f, materialShoreOutgoingParam (start f) u) ((hOpenDir f u).symm.trans hu)
      have hf : f = e := congrArg Prod.fst hp
      subst f
      have hv : materialShoreOutgoingParam (start e) u = t := congrArg Prod.snd hp
      exact Prod.ext rfl ((materialShoreOutgoingParam_apply_apply (start e) u).symm.trans
        (congrArg (materialShoreOutgoingParam (start e)) hv))
  let read := slitBoundaryProjection next dir hJoin
  have hRead (e : E) (t : I) : read (slitBoundaryPoint next e t) = dir e t := rfl
  have hContDir (e : E) : Continuous (dir e) := by
    change Continuous (slitDirectedEdgePath γ (e, start e))
    cases start e
    · exact hC e
    · exact (hC e).comp unitInterval.continuous_symm
  have hCont : Continuous read := continuous_slitBoundaryProjection next dir hJoin hContDir
  have hRep (z : SlitBoundaryOccurrence next) :
      (∃ e, z = slitBoundaryPoint next e 0) ∨
      (∃ (e : E) (t : I°), z = slitBoundaryPoint next e (MaterialCutOpen.openUnitParam t)) := by
    obtain ⟨⟨e,t⟩,rfl⟩ := Quotient.exists_rep z
    by_cases h₀ : t = 0
    · exact Or.inl ⟨e, by rw [h₀]; rfl⟩
    by_cases h₁ : t = 1
    · exact Or.inl ⟨next e, by rw [h₁]; exact slitBoundaryPoint_end next e⟩
    let u : I° := ⟨t.val, lt_of_le_of_ne t.property.1 (fun h ↦ h₀ (Subtype.ext h.symm)),
      lt_of_le_of_ne t.property.2 (fun h ↦ h₁ (Subtype.ext h))⟩
    exact Or.inr ⟨e,u,rfl⟩
  have hBij : Bijective read := by
    constructor
    · intro v w h
      rcases hRep v with ⟨e,rfl⟩ | ⟨e,t,rfl⟩ <;> rcases hRep w with ⟨f,rfl⟩ | ⟨f,u,rfl⟩
      · rw [hRead, hRead] at h
        rw [hInjZero h]
      · rw [hRead, hRead] at h
        exact (hAwayDir f u (h ▸ hStartAt e)).elim
      · rw [hRead, hRead] at h
        exact (hAwayDir e t (h.symm ▸ hStartAt f)).elim
      · rw [hRead, hRead] at h
        obtain ⟨et, _, hEt⟩ := hOpenUnique _ (hAwayDir e t)
        have hp := (hEt (e,t) rfl).trans (hEt (f,u) h.symm).symm
        have hE : e = f := congrArg Prod.fst hp
        have hT : t = u := congrArg Prod.snd hp
        rw [hE,hT]
    · intro x
      by_cases hx : x ∈ V
      · obtain ⟨e,he⟩ := hVExists x hx
        exact ⟨slitBoundaryPoint next e 0, he⟩
      · obtain ⟨⟨e,t⟩, ht, _⟩ := hOpenUnique x hx
        exact ⟨slitBoundaryPoint next e (MaterialCutOpen.openUnitParam t), ht⟩
  exact ⟨start, next, hCont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective read hBij), hRead⟩

end Homeomorphism

/-- From the interval presentation obtain complete continuous once-around
periods on the actual connected components. No orientation or nonempty
vertex set is required. -/
public theorem exists_periodic_component_traces_of_interval_fibers
    (γ : E → I → X) (hC : ∀ e, Continuous (γ e))
    (hEndAt : ∀ d : E × Bool, γ d.1 (if d.2 then 1 else 0) ∈ V)
    (hAway : ∀ e (t : I°), γ e (MaterialCutOpen.openUnitParam t) ∉ V)
    (hVertex : ∀ x ∈ V, Nonempty (Bool ≃ {d : E × Bool // γ d.1 (if d.2 then 1 else 0) = x}))
    (hOpen : ∀ x ∉ V, ∃! et : E × I°, γ et.1 (MaterialCutOpen.openUnitParam et.2) = x) :
    ∃ (path : ConnectedComponents X → ℝ → X) (T : ConnectedComponents X → ℝ),
      ∀ i, 0 < T i ∧ Continuous (path i) ∧ Periodic (path i) (T i) ∧
        InjOn (path i) (Ioc 0 (T i)) ∧ path i '' Ioc 0 (T i) = ConnectedComponents.mk ⁻¹' {i} := by
  classical
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := discreteTopology_bot _
  obtain ⟨_, next, H, _⟩ := exists_intervalOccurrenceHomeomorph_of_fibers γ hC hEndAt hAway hVertex hOpen
  have hEach (i : ConnectedComponents X) : ∃ (path : ℝ → X) (T : ℝ),
      0 < T ∧ Continuous path ∧ Periodic path T ∧
      InjOn path (Ioc 0 T) ∧ path '' Ioc 0 T = ConnectedComponents.mk ⁻¹' {i} := by
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe i
    let z := H.symm x
    let c := slitBoundaryCycle next z
    obtain ⟨n, hn, _, K, _, _⟩ := exists_slitBoundary_cycle_homeomorph_addCircle next c
    let : Fact (0 < (n : ℝ)) := ⟨by exact_mod_cast hn⟩
    let trace (t : ℝ) := H (K.symm (t : AddCircle (n : ℝ))).val
    have hRaw : Function.Periodic (fun t : ℝ ↦ (t : AddCircle (n : ℝ))) (n : ℝ) := by
      intro t
      change ((t + (n : ℝ) : ℝ) : AddCircle (n : ℝ)) = (t : AddCircle (n : ℝ))
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    refine ⟨trace, (n : ℝ), Fact.out, H.continuous.comp
      (continuous_subtype_val.comp (K.symm.continuous.comp (AddCircle.continuous_mk' _))),
      fun t ↦ congrArg (fun u ↦ H (K.symm u).val) (hRaw t), ?_, ?_⟩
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
  choose path T h using hEach
  exact ⟨path, T, h⟩

end LeanGeometry.Ilmanen1995
