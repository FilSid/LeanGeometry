module

public import LeanGeometry.Geometry.Kahler.DriftBochnerHessian
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Ring

/-! # Differentiating the gradient energy

The metric correction in the covariant Hessian cancels between the two
factors of a mixed gradient pairing. In particular the gradient of the
squared length of a gradient field is twice its covariant acceleration.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Mixed gradient pairings of smooth functions are smooth. -/
theorem IsPositiveForm.gradientPair_contMDiff (hw : IsPositiveForm w) (u v : FunR) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (hw.gradientPair u v) := by
  intro x
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  let e := achart V x
  have hz : e.val x ∈ e.val.target := e.val.map_source (mem_chart_source _ _)
  have hd := ((smooth_in_chart u e hz).fderiv_right (m := ∞) (by simp)).clm_apply
    (hw.chartGradient_smooth v e hz)
  apply hd.congr_of_eventuallyEq
  filter_upwards [e.val.open_target.eventually_mem hz] with z h
  exact hw.gradientPair_apply u v e h

theorem IsPositiveForm.gradientSq_contMDiff (hw : IsPositiveForm w) (u : FunR) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (hw.gradientSq u) := by
  rw [← funext (hw.gradientPair_self u)]
  exact hw.gradientPair_contMDiff u u

theorem IsPositiveForm.gradientSq_eq_chartRealMetric (hw : IsPositiveForm w)
    (u : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    hw.gradientSq u (e.val.symm (S y)) =
      chartRealMetric w e y (hw.chartRealGradient u e y) (hw.chartRealGradient u e y) := by
  rw [← hw.gradientPair_self, hw.gradientPair_eq_real_deriv u u e hy,
    hw.chartRealGradient_pairing u e hy]

/-- Product rule for the mixed pairing with a covariant derivative on each factor. -/
theorem IsPositiveForm.fderiv_gradientPair (hw : IsPositiveForm w) (u v : FunR)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (p : E) :
    let U := hw.chartRealGradient u e
    let W := hw.chartRealGradient v e
    fderiv ℝ (hw.gradientPair u v ∘ e.val.symm ∘ S) y p =
      chartRealMetric w e y (chartRealCovDeriv w e U y p) (W y) +
        chartRealMetric w e y (U y) (chartRealCovDeriv w e W y p) := by
  intro U W
  let g := u ∘ e.val.symm ∘ S
  have hg : ContDiffAt ℝ ∞ g y := (smooth_in_chart u e hy).comp y (S).contDiff.contDiffAt
  have hd := (hg.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have hW := (hw.chartRealGradient_smooth v e hy).differentiableAt (by simp)
  have he : hw.gradientPair u v ∘ e.val.symm ∘ S =ᶠ[𝓝 y] fun z ↦ fderiv ℝ g z (W z) := by
    filter_upwards [(S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)]
      with z hz
    exact hw.gradientPair_eq_real_deriv u v e hz
  rw [he.fderiv_eq, fderiv_clm_apply hd hW, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, hw.chartRealCovDeriv_gradient u e hy,
    hw.chartRealGradient_pairing u e hy, chartRealCovDeriv_apply,
    chartRealConnection_symm w e hy (W y) p, map_add]
  abel

/-- The gradient of the squared gradient length, including at critical points. -/
theorem IsPositiveForm.chartRealGradient_gradientSq (hw : IsPositiveForm w)
    (u U : FunR) (hU : ∀ x, U x = hw.gradientSq u x)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    let W := hw.chartRealGradient u e
    hw.chartRealGradient U e y = (2 : ℝ) • chartRealCovDeriv w e W y (W y) := by
  intro W
  apply (hw.chartRealMetric_invertible e hy).injective
  refine ContinuousLinearMap.ext fun p ↦ ?_
  have hu : ⇑U = hw.gradientPair u u :=
    funext fun x ↦ (hU x).trans (hw.gradientPair_self u x).symm
  rw [hw.chartRealGradient_pairing U e hy, hu, hw.fderiv_gradientPair u u e hy p,
    map_smul, _root_.smul_apply, smul_eq_mul,
    chartRealMetric_symm w e hy (W y) (chartRealCovDeriv w e W y p),
    hw.chartRealCovDeriv_gradient_symm u e hy p (W y),
    chartRealMetric_symm w e hy (chartRealCovDeriv w e W y (W y)) p]
  ring

end LeanGeometry.Kahler
