module

public import LeanGeometry.Geometry.Complex.ClosedForms
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Connected.Clopen

/-! # Holomorphic maps out of compact connected complex spaces in charts

Work directly in the given atlas. The maximum modulus principle on
each chart suffices to prove constancy. No condition on the rank
of any map into affine space is required.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set
open scoped Topology

variable {n m d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "W" => (Fin d → ℂ)

/-- Test the composition with an affine-valued holomorphic map in a
chart at the image point. -/
theorem differentiableAt_comp_chart {f : X → W}
    (hf : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ (f ∘ e.val.symm) z)
    {u : (Fin m → ℂ) → X} {a : Fin m → ℂ} (hc : ContinuousAt u a)
    (hu : ∀ e : Chart n X, u a ∈ e.val.source → DifferentiableAt ℂ (e.val ∘ u) a) :
    DifferentiableAt ℂ (f ∘ u) a := by
  let e := achart V (u a)
  have ha : u a ∈ e.val.source := mem_chart_source _ _
  apply ((hf e _ (e.val.map_source ha)).comp a (hu e ha)).congr_of_eventuallyEq
  filter_upwards [hc.eventually (e.val.open_source.eventually_mem ha)] with z hz
  simp only [Function.comp_apply, e.val.left_inv hz]

/-- A holomorphic map from a compact preconnected complex manifold to
affine space takes the same value at every pair of points. -/
theorem eq_of_compact_holomorphic [CompactSpace X] [PreconnectedSpace X] {f : X → W}
    (hf : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ (f ∘ e.val.symm) z)
    (x y : X) : f x = f y := by
  have hc : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun a ↦ ?_
    let e := achart V a
    have ha : a ∈ e.val.source := mem_chart_source _ _
    apply ((hf e _ (e.val.map_source ha)).continuousAt.comp (e.val.continuousAt ha)).congr
    filter_upwards [e.val.open_source.mem_nhds ha] with z hz
    simp only [Function.comp_apply, e.val.left_inv hz]
  let g : X → W := fun z ↦ f z - f y
  have hg : Continuous g := hc.sub continuous_const
  obtain ⟨b, -, hb⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩ hg.norm.continuousOn
  let S := {z | ‖g z‖ = ‖g b‖}
  have hs : IsClopen S := by
    refine ⟨isClosed_eq hg.norm continuous_const, isOpen_iff_mem_nhds.mpr ?_⟩
    intro a ha
    change ‖g a‖ = ‖g b‖ at ha
    let e := achart V a
    have h₁ : a ∈ e.val.source := mem_chart_source _ _
    have h₂ := e.val.map_source h₁
    have hd : ∀ᶠ z in 𝓝 (e.val a), DifferentiableAt ℂ (g ∘ e.val.symm) z := by
      filter_upwards [e.val.open_target.mem_nhds h₂] with z hz
      exact (hf e z hz).sub_const _
    have hm : IsLocalMax (norm ∘ (g ∘ e.val.symm)) (e.val a) := by
      refine Eventually.of_forall fun z ↦ ?_
      change ‖g (e.val.symm z)‖ ≤ ‖g (e.val.symm (e.val a))‖
      rw [e.val.left_inv h₁, ha]
      exact hb (mem_univ _)
    have hl := Complex.norm_eventually_eq_of_isLocalMax hd hm
    filter_upwards [(e.val.continuousAt h₁).tendsto.eventually hl,
      e.val.open_source.mem_nhds h₁] with z hz hz'
    simp only [Function.comp_apply, e.val.left_inv hz', e.val.left_inv h₁, ha] at hz
    exact hz
  have h : ∀ z, ‖g z‖ = ‖g b‖ := fun z ↦
    show z ∈ S by rw [hs.eq_univ ⟨b, rfl⟩]; exact mem_univ _
  simpa [g, sub_eq_zero] using (h x).trans (h y).symm

end LeanGeometry.Kahler
