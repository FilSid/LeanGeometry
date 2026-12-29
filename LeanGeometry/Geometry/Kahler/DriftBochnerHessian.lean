module

public import LeanGeometry.Geometry.Kahler.DriftBochnerDivergence
public import LeanGeometry.Geometry.Kahler.ConeDrift
import LeanGeometry.Geometry.Kahler.GradientDivergence
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith

/-! # Covariant Hessians and the weighted Laplacian

The covariant derivative of a gradient in the Euclidean chart is
self-adjoint in the real metric. Its trace is the real Laplacian,
with the factor of two dictated by the complex trace convention.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The real gradient in the Euclidean model of the chart. -/
@[expose] noncomputable def IsPositiveForm.chartRealGradient (hw : IsPositiveForm w)
    (u : FunR) (e : Chart n X) : E → E :=
  T ∘ hw.chartGradient u e ∘ S

theorem IsPositiveForm.chartRealGradient_smooth (hw : IsPositiveForm w)
    (u : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    ContDiffAt ℝ ∞ (hw.chartRealGradient u e) y :=
  (T).contDiff.contDiffAt.comp y
    ((hw.chartGradient_smooth u e hy).comp y (S).contDiff.contDiffAt)

theorem IsPositiveForm.chartRealGradient_pairing (hw : IsPositiveForm w)
    (u : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (p : E) :
    chartRealMetric w e y (hw.chartRealGradient u e y) p =
      fderiv ℝ (u ∘ e.val.symm ∘ S) y p := by
  change _ = fderiv ℝ ((u ∘ e.val.symm) ∘ S) y p
  simp only [chartRealMetric, realMetricPairing_apply, IsPositiveForm.chartRealGradient,
    Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
    hw.chartGradient_pairing u e hy, ContinuousLinearEquiv.comp_right_fderiv]
  rfl

theorem IsPositiveForm.gradientPair_eq_real_deriv (hw : IsPositiveForm w)
    (u v : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    hw.gradientPair u v (e.val.symm (S y)) =
      fderiv ℝ (u ∘ e.val.symm ∘ S) y (hw.chartRealGradient v e y) := by
  rw [hw.gradientPair_apply u v e hy, ← hw.chartRealGradient_pairing u e hy]
  simp only [chartRealMetric, realMetricPairing_apply, IsPositiveForm.chartRealGradient,
    Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, hw.chartGradient_pairing u e hy]

/-- The Hessian endomorphism paired with the metric gives the corrected second derivative. -/
theorem IsPositiveForm.chartRealCovDeriv_gradient (hw : IsPositiveForm w)
    (u : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (p q : E) :
    let U := hw.chartRealGradient u e
    let g := u ∘ e.val.symm ∘ S
    chartRealMetric w e y (chartRealCovDeriv w e U y p) q =
      fderiv ℝ (fderiv ℝ g) y p q - fderiv ℝ g y (chartRealConnection w e y p q) := by
  intro U g
  have he : fderiv ℝ g =ᶠ[𝓝 y] fun z ↦ chartRealMetric w e z (U z) := by
    filter_upwards [(S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)]
      with z hz
    exact ContinuousLinearMap.ext fun v ↦ (hw.chartRealGradient_pairing u e hz v).symm
  have hG := ((chartRealMetric_smooth w e hy).differentiableAt (by simp)).hasFDerivAt
  have hU := ((hw.chartRealGradient_smooth u e hy).differentiableAt (by simp)).hasFDerivAt
  have hd : fderiv ℝ (fderiv ℝ g) y p q =
      chartRealMetric w e y (fderiv ℝ U y p) q + fderiv ℝ (chartRealMetric w e) y p (U y) q := by
    rw [he.fderiv_eq, (hG.clm_apply hU).fderiv]
    rfl
  rw [hd, hw.chartRealConnection_metric e hy, ← hw.chartRealGradient_pairing u e hy,
    chartRealCovDeriv_apply, chartRealConnection_symm w e hy (U y) p, map_add, _root_.add_apply]
  abel

theorem IsPositiveForm.chartRealCovDeriv_gradient_symm (hw : IsPositiveForm w)
    (u : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (p q : E) :
    let H := chartRealCovDeriv w e (hw.chartRealGradient u e) y
    chartRealMetric w e y (H p) q = chartRealMetric w e y p (H q) := by
  have h : ContDiffAt ℝ ∞ (u ∘ e.val.symm ∘ S) y :=
    (smooth_in_chart u e hy).comp y (S).contDiff.contDiffAt
  dsimp only
  rw [chartRealMetric_symm w e hy p, hw.chartRealCovDeriv_gradient u e hy,
    hw.chartRealCovDeriv_gradient u e hy, (h.isSymmSndFDerivAt (by simp)).eq p q,
    chartRealConnection_symm w e hy p q]

/-- The trace of the covariant Hessian is the drift Laplacian plus its drift term. -/
theorem IsPositiveForm.chartRealCovDeriv_gradient_trace (hw : IsPositiveForm w)
    (f u : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    LinearMap.trace ℝ E (chartRealCovDeriv w e (hw.chartRealGradient u e) y).toLinearMap =
      hw.driftLaplacian f u (e.val.symm (S y)) + hw.gradientPair f u (e.val.symm (S y)) := by
  let W := hw.chartGradient u e
  let U := hw.chartRealGradient u e
  have htr : LinearMap.trace ℝ E (fderiv ℝ U y).toLinearMap =
      LinearMap.trace ℝ V (fderiv ℝ W (S y)).toLinearMap := by
    unfold U IsPositiveForm.chartRealGradient
    rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]
    exact LinearMap.trace_conj' (fderiv ℝ W (S y)).toLinearMap (T).toLinearEquiv
  have h := hw.scaledGradient_divergence 1 u e hy
  have h1 : hw.gradientPair 1 u (e.val.symm (S y)) = 0 := by
    rw [hw.gradientPair_apply 1 u e hy]
    change fderiv ℝ (fun _ : V ↦ (1 : ℝ)) (S y) _ = _
    rw [fderiv_const_apply, _root_.zero_apply]
  have hc (x : X) : (1 : FunR) x = 1 := rfl
  simp only [hc, one_smul, one_mul, h1, add_zero] at h
  have he : (chartRealCovDeriv w e U y).toLinearMap =
      (fderiv ℝ U y).toLinearMap + (chartRealConnection w e y (U y)).toLinearMap := rfl
  rw [he, map_add, htr, hw.chartRealConnection_trace e hy, hw.driftLaplacian_apply f u e hy,
    sub_add_cancel]
  unfold U IsPositiveForm.chartRealGradient
  rw [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  exact h

end LeanGeometry.Kahler
