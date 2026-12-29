module

public import LeanGeometry.Geometry.Kahler.DriftBochnerHessian
import LeanGeometry.Geometry.Kahler.DriftBochnerGradient
import LeanGeometry.Geometry.Kahler.DriftBochnerKato
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# The unweighted Bochner formula and parallel harmonic gradients

The covariant Hessian of a harmonic function vanishes at a local maximum of its
gradient length if the Ricci tensor is nonnegative in the gradient direction there.
The real parts of local holomorphic coordinates are an application in the proof
of Xu–Zhang, Theorem 1.2, after the flatness of the base has been established.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter
open scoped Manifold ContDiff Topology ComplexOrder MatrixOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Bochner's formula for the real Laplacian in a Kähler chart.
The trace of the square is the squared Hessian norm by self-adjointness. -/
theorem IsPositiveForm.chartRealCovDeriv_trace_gradientSq (hw : IsPositiveForm w)
    (u U : FunR) (hU : ∀ x, U x = hw.gradientSq u x)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    let W := hw.chartRealGradient u e
    let H := chartRealCovDeriv w e W
    LinearMap.trace ℝ E (chartRealCovDeriv w e (hw.chartRealGradient U e) y).toLinearMap =
      2 * (LinearMap.trace ℝ E ((H y).toLinearMap * (H y).toLinearMap) +
        chartRealMetric hw.ricci e y (W y) (W y) +
        fderiv ℝ (fun z ↦ LinearMap.trace ℝ E (H z).toLinearMap) y (W y)) := by
  intro W H
  let B := fun z ↦ H z (W z)
  have he : hw.chartRealGradient U e =ᶠ[𝓝 y] (2 : ℝ) • B := by
    filter_upwards [(S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)]
      with z hz
    exact hw.chartRealGradient_gradientSq u U hU e hz
  have hd : (chartRealCovDeriv w e (hw.chartRealGradient U e) y).toLinearMap =
      (2 : ℝ) • (chartRealCovDeriv w e B y).toLinearMap := by
    refine LinearMap.ext fun p ↦ ?_
    change chartRealCovDeriv w e (hw.chartRealGradient U e) y p =
      (2 : ℝ) • chartRealCovDeriv w e B y p
    rw [chartRealCovDeriv_apply, chartRealCovDeriv_apply, he.fderiv_eq, he.eq_of_nhds,
      fderiv_const_smul_field, Pi.smul_apply, Pi.smul_apply, map_smul,
      _root_.smul_apply, _root_.smul_apply, smul_add]
  have hW : ContDiffAt ℝ 2 W y := (hw.chartRealGradient_smooth u e hy).of_le (by simp)
  rw [hd, map_smul, smul_eq_mul]
  exact congrArg (2 * ·) (hw.chartRealCovDeriv_trace_acceleration e hy hW)

private theorem trace_nonpos_at_max (hw : IsPositiveForm w)
    (u : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    (hm : IsLocalMax (u ∘ e.val.symm) (S y)) :
    LinearMap.trace ℝ E (chartRealCovDeriv w e (hw.chartRealGradient u e) y).toLinearMap ≤ 0 := by
  have h : metricMatrix (ddC n X u) e (S y) ≤ 0 := by
    rw [metricMatrix_ddC u e hy]
    exact chartHessian_nonpos (ι := Fin n) (f := u ∘ e.val.symm) (x := S y)
      ((smooth_in_chart u e hy).of_le (by simp)) hm
  rw [hw.chartRealCovDeriv_gradient_trace u u e hy, hw.driftLaplacian_apply u u e hy,
    sub_add_cancel]
  exact mul_nonpos_of_nonneg_of_nonpos zero_le_two
    (Complex.nonpos_iff.mp (trace_inv_mul_nonpos h (hw.posDef e hy))).1

/-- A local maximum of the gradient length of a locally harmonic function
forces the Hessian to vanish under Ricci nonnegativity in the gradient direction. -/
theorem IsPositiveForm.chartRealCovDeriv_gradient_eq_zero_of_harmonic (hw : IsPositiveForm w)
    (u : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    (hharm : ∀ᶠ z in 𝓝 y,
      LinearMap.trace ℝ E (chartRealCovDeriv w e (hw.chartRealGradient u e) z).toLinearMap = 0)
    (hm : IsLocalMax (hw.gradientSq u ∘ e.val.symm) (S y))
    (hR : let v := hw.chartRealGradient u e y
          0 ≤ chartRealMetric hw.ricci e y v v) :
    chartRealCovDeriv w e (hw.chartRealGradient u e) y = 0 := by
  let U : FunR := ⟨hw.gradientSq u, hw.gradientSq_contMDiff u⟩
  let W := hw.chartRealGradient u e
  let H := chartRealCovDeriv w e W
  have he : (fun z ↦ LinearMap.trace ℝ E (H z).toLinearMap) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := hharm
  have ht := trace_nonpos_at_max hw U e hy hm
  rw [hw.chartRealCovDeriv_trace_gradientSq u U (fun _ ↦ rfl) e hy, he.fderiv_eq,
    fderiv_const_apply, _root_.zero_apply, add_zero] at ht
  have hs : LinearMap.trace ℝ E ((H y).toLinearMap * (H y).toLinearMap) ≤ 0 :=
    le_trans (le_add_of_nonneg_right hR) (nonpos_of_mul_nonpos_right ht zero_lt_two)
  refine ContinuousLinearMap.ext fun p ↦ ?_
  have hk := hw.chartRealMetric_apply_le_trace_sq e hy (H y)
    (hw.chartRealCovDeriv_gradient_symm u e hy) p
  have hp : 0 ≤ chartRealMetric w e y p p := by
    by_cases h : p = 0
    · rw [h, map_zero]
    rw [chartRealMetric, realMetricPairing_apply]
    exact (hw e _ hy (S p) ((S).map_ne_zero_iff.mpr h)).le
  have hz := hk.trans (mul_nonpos_of_nonneg_of_nonpos hp hs)
  change H y p = 0
  by_contra hn
  rw [chartRealMetric, realMetricPairing_apply] at hz
  exact not_lt_of_ge hz (hw e _ hy (S (H y p)) ((S).map_ne_zero_iff.mpr hn))

/-- A real part of a holomorphic germ is harmonic for every Kähler metric. -/
theorem IsPositiveForm.chartRealCovDeriv_gradient_trace_eq_zero_of_re (hw : IsPositiveForm w)
    (u : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    {h : V → ℂ} (hhol : ContDiffAt ℂ 2 h (S y))
    (hu : u ∘ e.val.symm =ᶠ[𝓝 (S y)] fun z ↦ (h z).re) :
    LinearMap.trace ℝ E (chartRealCovDeriv w e (hw.chartRealGradient u e) y).toLinearMap = 0 := by
  have hd : (ddC n X u).val e (S y) = 0 :=
    (ddC_apply u e hy).trans ((localDDC_congr hu).trans (extDeriv_dC_re_zero hhol))
  have hM : metricMatrix (ddC n X u) e (S y) = 0 := by
    refine metricMatrix_eq_of_eval _ _ fun p q ↦ ?_
    rw [hd, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_im, mul_zero]
    rfl
  rw [hw.chartRealCovDeriv_gradient_trace u u e hy, hw.driftLaplacian_apply u u e hy,
    sub_add_cancel, hM, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, mul_zero]

/-- Parallelism at a local maximum of the gradient length of the real part of
a holomorphic germ. Both the holomorphic germ and the extremum are chart-local. -/
theorem IsPositiveForm.chartRealCovDeriv_gradient_eq_zero_of_re_holomorphicAt
    (hw : IsPositiveForm w) (u : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    {h : V → ℂ} (hhol : ContDiffAt ℂ 2 h (S y))
    (hu : u ∘ e.val.symm =ᶠ[𝓝 (S y)] fun z ↦ (h z).re)
    (hm : IsLocalMax (hw.gradientSq u ∘ e.val.symm) (S y))
    (hR : let v := hw.chartRealGradient u e y
          0 ≤ chartRealMetric hw.ricci e y v v) :
    chartRealCovDeriv w e (hw.chartRealGradient u e) y = 0 := by
  refine hw.chartRealCovDeriv_gradient_eq_zero_of_harmonic u e hy ?_ hm hR
  have hc := (S).continuous.tendsto y
  filter_upwards [hc.eventually (e.val.open_target.eventually_mem hy),
    hc.eventually (hhol.eventually (by simp)), hc.eventually (eventually_eventually_nhds.mpr hu)]
    with z hz hh he
  exact hw.chartRealCovDeriv_gradient_trace_eq_zero_of_re u e hz hh he

/-- The gradient of a real holomorphic coordinate component of constant
gradient length is parallel on any Kähler manifold of nonnegative Ricci curvature. -/
theorem IsPositiveForm.chartRealCovDeriv_gradient_eq_zero_of_re_holomorphic
    (hw : IsPositiveForm w) (u : FunR) (h : X → ℂ)
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (h ∘ e.val.symm) z)
    (hu : ∀ x, u x = (h x).re) (hconst : ∃ c : ℝ, ∀ x, hw.gradientSq u x = c)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v, 0 ≤ hw.ricci.val e z ![v, Complex.I • v])
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    chartRealCovDeriv w e (hw.chartRealGradient u e) y = 0 := by
  refine hw.chartRealCovDeriv_gradient_eq_zero_of_re_holomorphicAt u e hy
    ((hhol e _ hy).of_le (by simp)) (Eventually.of_forall fun z ↦ hu _) ?_ ?_
  · obtain ⟨c, hc⟩ := hconst
    exact Eventually.of_forall fun z ↦ (hc (e.val.symm z)).trans_le (hc _).symm.le
  · dsimp only
    rw [chartRealMetric, realMetricPairing_apply]
    exact hR e _ hy _

end LeanGeometry.Kahler
