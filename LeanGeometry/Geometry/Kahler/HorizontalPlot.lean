module

public import LeanGeometry.Geometry.Complex.ClosedForms
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue

/-! # Constancy along horizontal plots

For the maximal-leaf step in Xu–Zhang, Theorem 1.2, a first integral whose
differential kills horizontal vectors is constant along every connected
horizontal plot. The argument only needs charts and pointwise derivatives.
-/

public section
namespace LeanGeometry.Kahler

open KAWA
open scoped Topology

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {Ω : Set A}

/-- A map with zero differential in target charts is constant on an open
preconnected domain. No compatibility between distinct charts is needed. -/
theorem eq_of_hasFDerivAt_chart_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) {f : A → Y} (hf : ContinuousOn f Ω)
    (hd : ∀ z ∈ Ω, ∀ q ∈ atlas E Y, f z ∈ q.source → HasFDerivAt (q ∘ f) (0 : A →L[ℝ] E) z)
    {x y : A} (hx : x ∈ Ω) (hy : y ∈ Ω) : f x = f y := by
  have : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.mp hc
  suffices hl : IsLocallyConstant (fun z : Ω ↦ f z) from
    hl.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun z ↦ ?_
  let q := chartAt E (f z)
  have hz : f z ∈ q.source := mem_chart_source _ _
  have hu := hf.isOpen_inter_preimage ho q.open_source
  have d (t : A) (ht : t ∈ Ω ∩ f ⁻¹' q.source) :=
    hd t ht.1 q (chart_mem_atlas _ _) ht.2
  have hv := hu.isOpen_inter_preimage_of_fderiv_eq_zero
    (fun t ht ↦ (d t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (d t ht).fderiv) {q (f z)}
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (hv.eventually_mem (show (z : A) ∈ _ from ⟨⟨z.property, hz⟩, rfl⟩))] with t ht
  exact q.injOn ht.1.2 hz ht.2

/-- A holomorphic map is constant along a real plot if its complex differential
annihilates all plot velocities. The two charted spaces may have different dimensions. -/
theorem eq_of_fderiv_comp_eq_zero {n m : ℕ} {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) {γ : A → X} (hγ : ContinuousOn γ Ω)
    {R : X → Y} (hR : Continuous R)
    (hd : ∀ (x : A), x ∈ Ω → ∀ (e : Chart n X) (q : Chart m Y), γ x ∈ e.val.source →
      R (γ x) ∈ q.val.source →
      DifferentiableAt ℂ (q.val ∘ R ∘ e.val.symm) (e.val (γ x)) ∧
      DifferentiableAt ℝ (e.val ∘ γ) x ∧
      ∀ v, fderiv ℂ (q.val ∘ R ∘ e.val.symm) (e.val (γ x))
        (fderiv ℝ (e.val ∘ γ) x v) = 0)
    {x y : A} (hx : x ∈ Ω) (hy : y ∈ Ω) : R (γ x) = R (γ y) := by
  refine eq_of_hasFDerivAt_chart_zero (E := Fin m → ℂ) ho hc
    (hR.comp_continuousOn hγ) ?_ hx hy
  intro z hz q hq hmem
  let e : Chart n X := ⟨chartAt (Fin n → ℂ) (γ z), chart_mem_atlas _ _⟩
  have he : γ z ∈ e.val.source := mem_chart_source _ _
  obtain ⟨dr, dg, hzero⟩ := hd z hz e ⟨q, hq⟩ he hmem
  have h := (dr.hasFDerivAt.restrictScalars ℝ).comp z dg.hasFDerivAt
  have dz : ((fderiv ℂ (q ∘ R ∘ e.val.symm) (e.val (γ z))).restrictScalars ℝ).comp
      (fderiv ℝ (e.val ∘ γ) z) = 0 := ContinuousLinearMap.ext hzero
  refine HasFDerivAt.congr_of_eventuallyEq (dz ▸ h) ?_
  filter_upwards [(hγ.continuousAt (ho.mem_nhds hz)).eventually
    (e.val.open_source.eventually_mem he)] with t ht
  simp only [Function.comp_apply, e.val.left_inv ht]

end LeanGeometry.Kahler
