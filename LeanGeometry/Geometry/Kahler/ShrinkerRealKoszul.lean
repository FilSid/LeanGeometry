module

public import LeanGeometry.Geometry.Kahler.GradientCartan
public import LeanGeometry.Geometry.Kahler.RealMetric
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith

/-! # The real Hessian in a Kähler chart

For a potential with holomorphic gradient the coordinate second derivative
differs from ddᶜ by the Koszul correction. We use the Euclidean real model
of the Riemannian metric, so the directions can be any real coordinate frame.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Filter
open scoped Manifold ContDiff Topology

noncomputable section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "W" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Real metric coefficients in a fixed Euclidean chart. -/
@[expose] def chartRealMetric (w : ↥(closedForms n X)) (e : Chart n X) (y : E) : Bilin :=
  realMetricPairing (w.val e (S y))

theorem chartRealMetric_symm (w : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    chartRealMetric w e y u v = chartRealMetric w e y v u := by
  obtain ⟨A,hA,ha⟩ := (w.property.2.1 e _ hy).2.2
  unfold chartRealMetric
  rw [realMetricPairing_apply, realMetricPairing_apply, ha, ha, Matrix.mulVec_smul,
    Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    I_mul_im, I_mul_im, ← star_hermitian_pairing hA, Complex.star_def, conj_re]

theorem chartRealMetric_smooth (w : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) :
    ContDiffAt ℝ ∞ (chartRealMetric w e) y := by
  have hB : ContDiff ℝ ∞ (realMetricPairing (n := n)) :=
    ContinuousLinearMap.contDiff («E» := W) (F := Bilin) _
  exact hB.contDiffAt.comp y (((w.property.2.1 e _ hy).1).comp y (S).contDiff.contDiffAt)

theorem fderiv_chartRealMetric (w : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (p u v : E) :
    fderiv ℝ (chartRealMetric w e) y p u v =
      fderiv ℝ (w.val e) (S y) (S p) ![S u, I • S v] := by
  have hd := ((w.property.2.1 e _ hy).1.differentiableAt (by simp)).hasFDerivAt
  have hB : HasFDerivAt (realMetricPairing (n := n)) realMetricPairing (w.val e (S y)) :=
    ContinuousLinearMap.hasFDerivAt («E» := W) (F := Bilin) _
  have h := hB.comp y (hd.comp y (S).hasFDerivAt)
  unfold chartRealMetric
  rw [show (fun y ↦ realMetricPairing (w.val e (S y))) =
    realMetricPairing ∘ (w.val e ∘ S) from rfl, h.fderiv]
  exact realMetricPairing_apply _ _ _

/-- Twice the lowered Christoffel symbol as a real covector in the third slot. -/
@[expose] def chartKoszul (w : ↥(closedForms n X)) (e : Chart n X) (y u v : E) :
    E →L[ℝ] ℝ :=
  let D := fderiv ℝ (chartRealMetric w e) y
  (D u).flip v + (D v).flip u - (D.flip u).flip v

theorem chartKoszul_apply (w : ↥(closedForms n X)) (e : Chart n X) (y u v p : E) :
    chartKoszul w e y u v p = fderiv ℝ (chartRealMetric w e) y u p v +
      fderiv ℝ (chartRealMetric w e) y v p u - fderiv ℝ (chartRealMetric w e) y p u v := rfl

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}

private theorem pairing_deriv (hw : IsPositiveForm w) (f : FunR) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    let p := f ∘ e.val.symm ∘ S
    let U := T ∘ hw.chartGradient f e ∘ S
    fderiv ℝ (fderiv ℝ p) y u v =
      chartRealMetric w e y (fderiv ℝ U y u) v + fderiv ℝ (chartRealMetric w e) y u (U y) v := by
  intro p U
  have heq : fderiv ℝ p =ᶠ[𝓝 y] fun x ↦ chartRealMetric w e x (U x) := by
    filter_upwards [(S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)]
      with x hx
    refine ContinuousLinearMap.ext fun r ↦ ?_
    change fderiv ℝ ((f ∘ e.val.symm) ∘ S) x r = _
    rw [ContinuousLinearEquiv.comp_right_fderiv]
    simp only [chartRealMetric, realMetricPairing_apply, U, Function.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply, hw.chartGradient_pairing f e hx]
    rfl
  have hG := ((chartRealMetric_smooth w e hy).differentiableAt (by simp)).hasFDerivAt
  have hU : DifferentiableAt ℝ U y := (T).differentiableAt.comp y
    (((hw.chartGradient_smooth f e hy).differentiableAt (by simp)).comp y (S).differentiableAt)
  rw [heq.fderiv_eq, (hG.clm_apply hU.hasFDerivAt).fderiv]
  rfl

/-- The Koszul-corrected coordinate Hessian is the real pairing of ddᶜf
when the gradient is holomorphic at the point. -/
theorem IsPositiveForm.hessian_sub_koszul (hw : IsPositiveForm w) (f : FunR) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (ha : DifferentiableAt ℂ (hw.chartGradient f e) (S y))
    (u v : E) :
    fderiv ℝ (fderiv ℝ (f ∘ e.val.symm ∘ S)) y u v -
      1 / 2 * chartKoszul w e y u v (T (hw.chartGradient f e (S y))) =
      chartRealMetric (ddC n X f) e y u v := by
  let p := f ∘ e.val.symm ∘ S
  let U := T ∘ hw.chartGradient f e ∘ S
  have hp : ContDiffAt ℝ ∞ p y := (smooth_in_chart f e hy).comp y (S).contDiff.contDiffAt
  have hsym := (hp.isSymmSndFDerivAt (by simp)).eq u v
  have hcart : 2 * chartRealMetric (ddC n X f) e y u v =
      fderiv ℝ (chartRealMetric w e) y (U y) u v +
      chartRealMetric w e y (fderiv ℝ U y u) v +
      chartRealMetric w e y (fderiv ℝ U y v) u := by
    rw [chartRealMetric_symm w e hy _ u, fderiv_chartRealMetric w e hy]
    have h := hw.gradient_cartan f e hy (S u) (I • S v)
    change 2 * (ddC n X f).val e (S y) ![S u, I • S v] = _ at h
    simp only [chartRealMetric, realMetricPairing_apply, U, Function.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.comp_fderiv,
      ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [ha.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars',
      map_smul] at h
    rw [ha.fderiv_restrictScalars ℝ]
    exact h
  have hpair (u v : E) : fderiv ℝ (fderiv ℝ p) y u v =
      chartRealMetric w e y (fderiv ℝ U y u) v + fderiv ℝ (chartRealMetric w e) y u (U y) v :=
    pairing_deriv hw f e hy u v
  change fderiv ℝ (fderiv ℝ p) y u v - 1 / 2 * chartKoszul w e y u v (U y) = _
  rw [chartKoszul_apply]
  linarith only [hsym, hcart, hpair u v, hpair v u]

end
end LeanGeometry.Kahler
