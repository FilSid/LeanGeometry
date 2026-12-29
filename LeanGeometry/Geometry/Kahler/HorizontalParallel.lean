module

public import LeanGeometry.Geometry.Kahler.DriftBochnerDivergence
public import LeanGeometry.Geometry.Complex.Wirtinger
import LeanGeometry.Geometry.Kahler.HorizontalBackwardZero
import LeanGeometry.Geometry.Kahler.FiberVarianceTrace
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith

/-! # A holomorphic self-adjoint endomorphism is parallel

Raise an index of a closed real (1,1) form using the ambient metric.
When the antiholomorphic derivative vanishes, its covariant derivative
is complex linear in both arguments. Self-adjointness in the second
argument forces this derivative to vanish. We also give the corresponding
compatibility identity for the lowered form.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "T" => euclideanModelEquiv n

private theorem raised_pairing (hw : IsPositiveForm w) (b : ↥(closedForms n X))
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (v t : E) :
    let P := (metricMatrix w e (S y))⁻¹ * metricMatrix b e (S y)
    chartRealMetric w e y (T (P *ᵥ S v)) t = chartRealMetric b e y v t := by
  intro P
  have hAP : metricMatrix w e (S y) * P = metricMatrix b e (S y) :=
    Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hw.posDef e hy).det_pos.ne')
  rw [chartRealMetric_symm w e hy, chartRealMetric_symm b e hy]
  simp only [chartRealMetric, realMetricPairing_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [metricMatrix_eval w e hy, metricMatrix_eval b e hy, mulVec_smul, mulVec_mulVec,
    hAP, mulVec_smul]

private theorem raised_deriv {P : V → M} {y : E}
    (hd : DifferentiableAt ℝ P (S y)) (v : E) :
    let W := fun x ↦ T (P (S x) *ᵥ S v)
    DifferentiableAt ℝ W y ∧ ∀ u, fderiv ℝ W y u = T (fderiv ℝ P (S y) (S u) *ᵥ S v) := by
  let A := fun x ↦ P x *ᵥ S v
  have hA : DifferentiableAt ℝ A (S y) := by
    refine differentiableAt_pi.mpr fun i ↦ ?_
    simp only [A, mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun j _ ↦
      (differentiableAt_pi.mp (differentiableAt_pi.mp hd i) j).mul_const _
  change DifferentiableAt ℝ (T ∘ A ∘ S) y ∧ ∀ u, fderiv ℝ (T ∘ A ∘ S) y u = _
  refine ⟨(T).differentiableAt.comp y (hA.comp y (S).differentiableAt), fun u ↦ ?_⟩
  rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]
  change T (fderiv ℝ A (S y) (S u)) = _
  unfold A
  erw [fderiv_matrix_mulVec_apply hd (differentiableAt_const (S v))]
  rw [fderiv_const_apply, _root_.zero_apply, mulVec_zero, add_zero]

private theorem lowered_deriv (hw : IsPositiveForm w) (b : ↥(closedForms n X))
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (u v t : E) :
    let P := fun x (p : E) ↦ T (((metricMatrix w e (S x))⁻¹ * metricMatrix b e (S x)) *ᵥ S p)
    chartRealMetric w e y
      (chartRealCovDeriv w e (fun x ↦ P x v) y u - P y (chartRealConnection w e y u v)) t =
        fderiv ℝ (chartRealMetric b e) y u v t -
          chartRealMetric b e y (chartRealConnection w e y u v) t -
          chartRealMetric b e y v (chartRealConnection w e y u t) := by
  intro P
  have hp := (hw.contDiffAt_inverse_mul_metricMatrix b e hy).differentiableAt (by simp)
  have hP : DifferentiableAt ℝ (fun x ↦ P x v) y := (raised_deriv hp v).1
  have hd := (chartRealMetric_smooth w e hy).differentiableAt (by simp)
  have he : (fun x ↦ chartRealMetric w e x (P x v)) =ᶠ[𝓝 y]
      (fun x ↦ chartRealMetric b e x v) := by
    filter_upwards [(S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)]
      with x hx
    exact ContinuousLinearMap.ext (raised_pairing hw b e hx v)
  have hb := (chartRealMetric_smooth b e hy).differentiableAt (by simp)
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply hd hP, fderiv_clm_apply hb (differentiableAt_const v)] at h
  have hh := congrArg (fun D : E →L[ℝ] E →L[ℝ] ℝ ↦ D u t) h
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    fderiv_const_apply, _root_.zero_apply, map_zero, zero_add] at hh
  have hpair (x q) : chartRealMetric w e y (P y x) q = chartRealMetric b e y x q :=
    raised_pairing hw b e hy x q
  rw [hw.chartRealConnection_metric e hy, hpair] at hh
  rw [chartRealCovDeriv_apply, chartRealConnection_symm w e hy (P y v) u,
    map_sub, map_add, _root_.sub_apply, _root_.add_apply, hpair]
  linarith only [hh]

private theorem matrix_deriv_rotate {P : V → M} {z : V}
    (hbar : ∀ v, wirtingerBar P z v = 0) (v : V) :
    fderiv ℝ P z (I • v) = I • fderiv ℝ P z v := by
  have h := hbar v
  rw [wirtingerBar] at h
  have he := congrArg (I • ·) ((smul_eq_zero.mp h).resolve_left (inv_ne_zero two_ne_zero))
  rw [smul_add, smul_smul, I_mul_I, neg_one_smul, smul_zero, ← sub_eq_add_neg] at he
  exact (sub_eq_zero.mp he).symm

/-- The raised form is parallel wherever its antiholomorphic derivative
vanishes. The form need neither be positive nor define a projection. -/
theorem IsPositiveForm.chartRealCovDeriv_raised_of_wirtingerBar_eq_zero
    (hw : IsPositiveForm w) (b : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target)
    (hbar : ∀ t, wirtingerBar (fun z ↦ (metricMatrix w e z)⁻¹ * metricMatrix b e z) (S y) t = 0)
    (u v : E) :
    let P := fun x (p : E) ↦ T (((metricMatrix w e (S x))⁻¹ * metricMatrix b e (S x)) *ᵥ S p)
    chartRealCovDeriv w e (fun x ↦ P x v) y u = P y (chartRealConnection w e y u v) := by
  intro P
  let A := fun z ↦ (metricMatrix w e z)⁻¹ * metricMatrix b e z
  let C := fun r p ↦ chartRealCovDeriv w e (fun x ↦ P x p) y r -
    P y (chartRealConnection w e y r p)
  have hd : DifferentiableAt ℝ A (S y) :=
    (hw.contDiffAt_inverse_mul_metricMatrix b e hy).differentiableAt (by simp)
  have hC (r p : E) : C r p = T (fderiv ℝ A (S y) (S r) *ᵥ S p) +
      chartRealConnection w e y r (P y p) - P y (chartRealConnection w e y r p) := by
    unfold C
    rw [chartRealCovDeriv_apply, chartRealConnection_symm w e hy _ r,
      (raised_deriv hd p).2 r]
  have hP (p : E) : P y (I • p) = I • P y p := by
    change T (A (S y) *ᵥ (I • S p)) = _
    rw [mulVec_smul]
    rfl
  have h₁ (r p : E) : C (I • r) p = I • C r p := by
    rw [hC, hC, show S (I • r) = I • S r from rfl, matrix_deriv_rotate hbar,
      smul_mulVec, chartRealConnection_symm w e hy (I • r),
      chartRealConnection_symm w e hy (I • r), hw.chartRealConnection_rotate e hy,
      hw.chartRealConnection_rotate e hy, chartRealConnection_symm w e hy _ r,
      chartRealConnection_symm w e hy p r, hP, smul_sub, smul_add]
    rfl
  have h₂ (r p : E) : C r (I • p) = I • C r p := by
    rw [hC, hC, show S (I • p) = I • S p from rfl, mulVec_smul, hP,
      hw.chartRealConnection_rotate e hy, hw.chartRealConnection_rotate e hy, hP,
      smul_sub, smul_add]
    rfl
  have hs (r p t : E) :
      chartRealMetric w e y (C r p) t = chartRealMetric w e y (C r t) p := by
    unfold C
    rw [lowered_deriv hw b e hy, lowered_deriv hw b e hy, fderiv_chartRealMetric_symm b e hy r,
      chartRealMetric_symm b e hy p, chartRealMetric_symm b e hy t]
    ring
  apply (hw.chartRealMetric_invertible e hy).injective
  refine ContinuousLinearMap.ext fun t ↦ ?_
  have h := hs (I • u) v (I • t)
  rw [h₁, h₁, h₂, smul_smul, I_mul_I, neg_one_smul, chartRealMetric_rotate w e hy,
    map_neg, _root_.neg_apply, hs u t v] at h
  have hz : chartRealMetric w e y (C u v) t = 0 := by linarith only [h]
  unfold C at hz
  rw [map_sub, _root_.sub_apply, sub_eq_zero] at hz
  exact hz

/-- Equivalently, the original connection preserves the bilinear form
obtained before raising the index. -/
theorem IsPositiveForm.chartRealConnection_metric_of_wirtingerBar_eq_zero
    (hw : IsPositiveForm w) (b : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target)
    (hbar : ∀ t, wirtingerBar (fun z ↦ (metricMatrix w e z)⁻¹ * metricMatrix b e z) (S y) t = 0)
    (u v t : E) :
    fderiv ℝ (chartRealMetric b e) y u v t =
      chartRealMetric b e y (chartRealConnection w e y u v) t +
        chartRealMetric b e y v (chartRealConnection w e y u t) := by
  have h := lowered_deriv hw b e hy u v t
  dsimp only at h
  rw [hw.chartRealCovDeriv_raised_of_wirtingerBar_eq_zero b e hy hbar u v, sub_self,
    map_zero, _root_.zero_apply] at h
  linarith only [h]

end LeanGeometry.Kahler
