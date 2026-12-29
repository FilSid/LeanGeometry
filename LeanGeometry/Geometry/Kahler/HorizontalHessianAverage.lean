module

public import LeanGeometry.Geometry.Kahler.DriftBochnerHessian
import LeanGeometry.Geometry.Kahler.DriftBochnerKato
import Mathlib.Tactic.Linarith

/-! # The rotation-invariant part of the real Hessian

In any Kähler chart the average of the Hessian and its rotation is
the pairing of ddᶜ. When this average is a projection, equality of
the two real traces forces the full Hessian to be that projection.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex
open scoped Manifold ContDiff

private theorem defect_trace_zero {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (H P J : Module.End ℝ F)
    (hJ : J * J = -1) (hp : P * P = P)
    (havg : -(J * H * J) = P + P - H)
    (ht : LinearMap.trace ℝ F (H * H) = LinearMap.trace ℝ F H) :
    LinearMap.trace ℝ F ((H - P) * (H - P)) = 0 := by
  have hrot (A : Module.End ℝ F) :
      LinearMap.trace ℝ F (-(J * A * J)) = LinearMap.trace ℝ F A := by
    rw [map_neg, LinearMap.trace_mul_comm ℝ (J * A), ← mul_assoc, hJ, neg_one_mul,
      map_neg, neg_neg]
  have htr := hrot H
  rw [havg, map_sub, map_add] at htr
  have hs : -(J * (H * H) * J) = -(J * H * J) * -(J * H * J) := by
    rw [neg_mul_neg, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc (J * H) J J,
      hJ, mul_neg_one, neg_mul, neg_mul]
  have hsq := hrot (H * H)
  rw [hs, havg] at hsq
  simp only [sub_mul, mul_sub, add_mul, mul_add, hp, map_add, map_sub] at hsq ⊢
  linarith only [htr, hsq, ht]

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

omit [IsManifold 𝓘(ℂ, V) ω X] in
private theorem rotated_pairing (w : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (p q : E) :
    chartRealMetric w e y (I • p) q = w.val e (S y) ![S p, S q] := by
  have h := chartRealMetric_rotate w e hy p (-(I • q))
  rw [smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg] at h
  rw [h, chartRealMetric, realMetricPairing_apply, map_neg,
    show S (I • q) = I • S q from rfl, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]

/-- The real bilinear form of ddᶜp is the rotation average of the covariant Hessian. -/
theorem IsPositiveForm.chartRealCovDeriv_gradient_average (hw : IsPositiveForm w)
    (p : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    let H := chartRealCovDeriv w e (hw.chartRealGradient p e) y
    chartRealMetric w e y (H u) v + chartRealMetric w e y (H (I • u)) (I • v) =
      2 * chartRealMetric (ddC n X p) e y u v := by
  let W := hw.chartRealGradient p e
  have hcart : 2 * chartRealMetric (ddC n X p) e y u v =
      fderiv ℝ (chartRealMetric w e) y (W y) u v +
      chartRealMetric w e y (fderiv ℝ W y u) v +
      chartRealMetric w e y (I • u) (fderiv ℝ W y (I • v)) := by
    rw [rotated_pairing w e hy, fderiv_chartRealMetric w e hy]
    simp only [chartRealMetric, realMetricPairing_apply, W, IsPositiveForm.chartRealGradient,
      Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    exact hw.gradient_cartan p e hy (S u) (I • S v)
  dsimp only
  rw [hw.chartRealCovDeriv_gradient_symm p e hy (I • u), hcart,
    hw.chartRealConnection_metric e hy, chartRealCovDeriv_apply, chartRealCovDeriv_apply,
    hw.chartRealConnection_rotate e hy, map_add, _root_.add_apply, map_add,
    chartRealMetric_rotate w e hy]
  abel

/-- If the rotation average is represented by a projection, matching traces
of the Hessian and its square eliminate the rotation-anti-invariant part. -/
theorem IsPositiveForm.chartRealCovDeriv_gradient_eq_of_trace (hw : IsPositiveForm w)
    (p : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (P : E →L[ℝ] E)
    (hP : ∀ v, P (P v) = P v)
    (hmetric : ∀ u v, chartRealMetric w e y (P u) v = chartRealMetric (ddC n X p) e y u v)
    (ht : let H := (chartRealCovDeriv w e (hw.chartRealGradient p e) y).toLinearMap
          LinearMap.trace ℝ E (H * H) = LinearMap.trace ℝ E H) (v : E) :
    chartRealCovDeriv w e (hw.chartRealGradient p e) y v = P v := by
  let H := chartRealCovDeriv w e (hw.chartRealGradient p e) y
  let J := (I • ContinuousLinearMap.id ℝ E).toLinearMap
  have hJ : J * J = -1 := by
    refine LinearMap.ext fun u ↦ ?_
    change I • I • u = -u
    rw [smul_smul, I_mul_I, neg_one_smul]
  have havg : -(J * H.toLinearMap * J) = P.toLinearMap + P.toLinearMap - H.toLinearMap := by
    refine LinearMap.ext fun u ↦ ?_
    change -(I • H (I • u)) = P u + P u - H u
    apply (hw.chartRealMetric_invertible e hy).injective
    refine ContinuousLinearMap.ext fun q ↦ ?_
    have hr : chartRealMetric w e y (-(I • H (I • u))) q =
        chartRealMetric w e y (H (I • u)) (I • q) := by
      rw [← chartRealMetric_rotate w e hy (-(I • H (I • u))) q,
        smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]
    rw [hr, map_sub, map_add, _root_.sub_apply, _root_.add_apply, hmetric]
    have hh := hw.chartRealCovDeriv_gradient_average p e hy u q
    dsimp only [H] at hh ⊢
    linarith only [hh]
  have hPsymm (u q) : chartRealMetric w e y (P u) q = chartRealMetric w e y u (P q) := by
    rw [chartRealMetric_symm w e hy u, hmetric, hmetric, chartRealMetric_symm (ddC n X p) e hy]
  let D := H - P
  have hD (u q) : chartRealMetric w e y (D u) q = chartRealMetric w e y u (D q) := by
    simp only [D, H, _root_.sub_apply]
    rw [map_sub, map_sub, _root_.sub_apply, hPsymm,
      hw.chartRealCovDeriv_gradient_symm p e hy]
  have hz : LinearMap.trace ℝ E (D.toLinearMap * D.toLinearMap) = 0 :=
    defect_trace_zero H.toLinearMap P.toLinearMap J hJ (LinearMap.ext hP) havg ht
  have hk := hw.chartRealMetric_apply_le_trace_sq e hy D hD v
  rw [hz, mul_zero] at hk
  by_contra hn
  have hq : D v ≠ 0 := sub_ne_zero.mpr hn
  rw [chartRealMetric, realMetricPairing_apply] at hk
  exact not_lt_of_ge hk (hw e _ hy (S (D v)) ((S).map_ne_zero_iff.mpr hq))

end LeanGeometry.Kahler
