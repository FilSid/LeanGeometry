module

public import LeanGeometry.Geometry.Kahler.DriftBochnerGradient
public import LeanGeometry.Geometry.Kahler.RicciShrinker
import LeanGeometry.Geometry.Kahler.DriftBochnerKato
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith

/-! # Weighted Bochner identity and gradient estimate on a Kähler shrinker

For a real eigenfunction of the drift Laplacian the curvature and potential
terms combine to give the original positive scale. Taking the trace in
the chart metric gives a pointwise estimate valid even at critical points.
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

private theorem cov_deriv_energy (hw : IsPositiveForm w)
    (u U : FunR) (hU : ∀ x, U x = hw.gradientSq u x)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    let W := hw.chartRealGradient u e
    let H := chartRealCovDeriv w e W
    (chartRealCovDeriv w e (hw.chartRealGradient U e) y).toLinearMap =
      (2 : ℝ) • (chartRealCovDeriv w e (fun z ↦ H z (W z)) y).toLinearMap := by
  intro W H
  let B := fun z ↦ H z (W z)
  have he : hw.chartRealGradient U e =ᶠ[𝓝 y] (2 : ℝ) • B := by
    filter_upwards [(S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)]
      with z hz
    exact hw.chartRealGradient_gradientSq u U hU e hz
  refine LinearMap.ext fun p ↦ ?_
  change chartRealCovDeriv w e (hw.chartRealGradient U e) y p =
    (2 : ℝ) • chartRealCovDeriv w e B y p
  rw [chartRealCovDeriv_apply, chartRealCovDeriv_apply, he.fderiv_eq, he.eq_of_nhds,
    fderiv_const_smul_field, Pi.smul_apply, Pi.smul_apply, map_smul,
    _root_.smul_apply, _root_.smul_apply, smul_add]

variable [T3Space X] {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

private theorem ricci_add_hessian (hs : IsKahlerRicciShrinker w f a)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (p : E) :
    chartRealMetric hs.positive.ricci e y p p +
      chartRealMetric w e y (chartRealCovDeriv w e (hs.positive.chartRealGradient f e) y p) p =
        a * chartRealMetric w e y p p := by
  have hC : fderiv ℝ (f ∘ e.val.symm ∘ S) y (chartRealConnection w e y p p) =
      1 / 2 * chartKoszul w e y p p (T (hs.positive.chartGradient f e (S y))) := by
    rw [← hs.positive.chartRealGradient_pairing f e hy, chartRealMetric_symm w e hy,
      hs.positive.chartRealConnection_lower e hy]
    rfl
  rw [hs.positive.chartRealCovDeriv_gradient f e hy, hC,
    hs.positive.hessian_sub_koszul f e hy ((hs.holomorphic e _ hy).differentiableAt (by simp))]
  simp only [chartRealMetric, realMetricPairing_apply]
  exact congrArg (fun b : ↥(closedForms n X) ↦ b.val e (S y) ![S p, Complex.I • S p])
    hs.equation

private theorem fderiv_trace_hessian (hs : IsKahlerRicciShrinker w f a)
    (u U : FunR) (hU : ∀ x, U x = hs.positive.gradientSq u x)
    {rate : ℝ} (hu : ∀ x, hs.positive.driftLaplacian f u x = -rate * u x)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    let W := hs.positive.chartRealGradient u e
    let H := chartRealCovDeriv w e W
    let x := e.val.symm (S y)
    chartRealMetric hs.positive.ricci e y (W y) (W y) +
      fderiv ℝ (fun z ↦ LinearMap.trace ℝ E (H z).toLinearMap) y (W y) =
        (a - rate) * U x + hs.positive.gradientPair f U x / 2 := by
  intro W H x
  let g := u ∘ e.val.symm ∘ S
  let b : FunR := ⟨hs.positive.gradientPair f u, hs.positive.gradientPair_contMDiff f u⟩
  have hg : ContDiffAt ℝ ∞ g y := (smooth_in_chart u e hy).comp y (S).contDiff.contDiffAt
  have hb : ContDiffAt ℝ ∞ (b ∘ e.val.symm ∘ S) y :=
    (smooth_in_chart b e hy).comp y (S).contDiff.contDiffAt
  have he : (fun z ↦ LinearMap.trace ℝ E (H z).toLinearMap) =ᶠ[𝓝 y]
      (-rate) • g + b ∘ e.val.symm ∘ S := by
    filter_upwards [(S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)]
      with z hz
    rw [hs.positive.chartRealCovDeriv_gradient_trace f u e hz, hu]
    rfl
  have hg' : fderiv ℝ g y (W y) = U x := by
    rw [hU, ← hs.positive.gradientPair_self]
    exact (hs.positive.gradientPair_eq_real_deriv u u e hy).symm
  have hu' : U x = chartRealMetric w e y (W y) (W y) :=
    (hU x).trans (hs.positive.gradientSq_eq_chartRealMetric u e hy)
  have hD : hs.positive.gradientPair f U x = 2 * chartRealMetric w e y
      (hs.positive.chartRealGradient f e y) (H y (W y)) := by
    unfold x
    rw [hs.positive.gradientPair_eq_real_deriv f U e hy,
      hs.positive.chartRealGradient_gradientSq u U hU e hy, map_smul, smul_eq_mul,
      hs.positive.chartRealGradient_pairing f e hy]
  have hd := (hg.differentiableAt (by simp)).const_smul (-rate)
  rw [he.fderiv_eq, fderiv_add hd (hb.differentiableAt (by simp)), fderiv_const_smul_field,
    _root_.add_apply, Pi.smul_apply, _root_.smul_apply, smul_eq_mul, hg']
  rw [show ⇑b = hs.positive.gradientPair f u from rfl, hs.positive.fderiv_gradientPair f u e hy]
  linarith only [hD, ricci_add_hessian hs e hy (W y), congrArg (a * ·) hu']

/-- The weighted Bochner identity in every holomorphic chart, with the
trace of the square of the covariant Hessian in the real chart model. -/
theorem IsKahlerRicciShrinker.driftLaplacian_gradientSq_eq (hs : IsKahlerRicciShrinker w f a)
    (u U : FunR) (hU : ∀ x, U x = hs.positive.gradientSq u x)
    {rate : ℝ} (hu : ∀ x, hs.positive.driftLaplacian f u x = -rate * u x)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    let H := (chartRealCovDeriv w e (hs.positive.chartRealGradient u e) y).toLinearMap
    let x := e.val.symm (S y)
    hs.positive.driftLaplacian f U x =
      2 * LinearMap.trace ℝ E (H * H) + 2 * (a - rate) * U x := by
  intro H x
  have hW : ContDiffAt ℝ 2 (hs.positive.chartRealGradient u e) y :=
    (hs.positive.chartRealGradient_smooth u e hy).of_le (by simp)
  have ht := hs.positive.chartRealCovDeriv_gradient_trace f U e hy
  rw [cov_deriv_energy hs.positive u U hU e hy, map_smul, smul_eq_mul,
    hs.positive.chartRealCovDeriv_trace_acceleration e hy hW] at ht
  have hd := fderiv_trace_hessian hs u U hU hu e hy
  dsimp only at hd
  linarith only [ht, hd]

/-- Denominator-free Bochner–Kato estimate, valid also where the gradient vanishes. -/
theorem IsKahlerRicciShrinker.driftLaplacian_gradientSq_ge (hs : IsKahlerRicciShrinker w f a)
    (u U : FunR) (hU : ∀ x, U x = hs.positive.gradientSq u x)
    {rate : ℝ} (hu : ∀ x, hs.positive.driftLaplacian f u x = -rate * u x)
    (x : X) :
    4 * (a - rate) * U x ^ 2 + hs.positive.gradientSq U x ≤
      2 * U x * hs.positive.driftLaplacian f U x := by
  let e := achart V x
  let y := T (e.val x)
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hy : S y ∈ e.val.target := by
    unfold y
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact e.val.map_source hx
  have hxy : e.val.symm (S y) = x := by
    unfold y
    rw [ContinuousLinearEquiv.symm_apply_apply, e.val.left_inv hx]
  let W := hs.positive.chartRealGradient u e
  let H := chartRealCovDeriv w e W y
  have ht := hs.driftLaplacian_gradientSq_eq u U hU hu e hy
  dsimp only at ht
  rw [hxy] at ht
  have hk := hs.positive.chartRealMetric_apply_le_trace_sq e hy H
    (hs.positive.chartRealCovDeriv_gradient_symm u e hy) (W y)
  have h₁ := hs.positive.gradientSq_eq_chartRealMetric u e hy
  have h₂ := hs.positive.gradientSq_eq_chartRealMetric U e hy
  rw [hxy, ← hU] at h₁
  rw [hxy, hs.positive.chartRealGradient_gradientSq u U hU e hy] at h₂
  simp only [map_smul, _root_.smul_apply, smul_eq_mul] at h₂
  rw [← h₁] at hk
  rw [ht, h₂]
  linarith only [hk]

end LeanGeometry.Kahler
