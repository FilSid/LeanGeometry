module

import all LeanGeometry.Ilmanen1995.AffineHeightTest
import all LeanGeometry.Ilmanen1995.HeightRadialDerivative
import all LeanGeometry.Ilmanen1995.SurfaceHeightCutoff
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A corrected mean-value formula for an affine function nonnegative on the support -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

namespace SurfaceHeight

variable {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]

private theorem variation_bound
    (h : IsWeakStaticSurfaceShrinker W) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (v : E) {y : E} {r A : ℝ} (hr : 0 < r)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y r → u x ∈ Icc 0 A) :
    surfaceVarifoldFirstVariation W (test u v y r) ≤
      ((‖y‖+r)/2) * (r * (A + r * ‖v‖)) * (surfaceVarifoldMass W).real (Metric.ball y r) := by
  let Y := test u v y r
  let U : Set (SurfaceVarifoldPoint E) := Prod.fst ⁻¹' Metric.ball y r
  have hm : MeasurableSet U := measurable_fst Metric.isOpen_ball.measurableSet
  have hi : Integrable (surfaceVarifoldDriftTest Y) W :=
    (continuous_surfaceVarifoldDriftTest (test_smooth hu v y r).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_surfaceVarifoldDriftTest (test_compact u v y hr))
  have he : W.real U = (surfaceVarifoldMass W).real (Metric.ball y r) := by
    rw [measureReal_def,measureReal_def,surfaceVarifoldMass,
      Measure.map_apply measurable_fst Metric.isOpen_ball.measurableSet]
  let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hf : W U ≠ ⊤ := by
    simpa [U,surfaceVarifoldMass,Measure.map_apply measurable_fst Metric.isOpen_ball.measurableSet]
      using (measure_ball_lt_top (μ := surfaceVarifoldMass W) (x := y) (r := r)).ne
  have ho (q : SurfaceVarifoldPoint E) (hq : q ∉ U) : surfaceVarifoldDriftTest Y q = 0 := by
    simp only [surfaceVarifoldDriftTest,Y,test_zero u v hr hq,inner_zero_right]
  have hs : ∀ᵐ q ∂W, q.1 ∈ (surfaceVarifoldMass W).support :=
    ae_of_ae_map measurable_fst.aemeasurable (Measure.support_mem_ae (μ := surfaceVarifoldMass W))
  let C := (‖y‖+r) * (r * (A + r * ‖v‖))
  have hb : (∫ q in U, surfaceVarifoldDriftTest Y q ∂W) ≤ ∫ _ in U, C ∂W := by
    apply integral_mono_ae hi.integrableOn (integrableOn_const hf)
    filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae hs] with q hq hq'
    have hz : ‖q.1-y‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hq
    have hz' : ‖q.1‖ ≤ ‖y‖+r := by
      linarith [norm_sub_norm_le q.1 y]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul ((norm_surfaceVarifoldNormalPosition_le q).trans hz')
        (test_bound v hq (ha _ hq' hq)) (norm_nonneg _) (by positivity))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero ho] at hb
  rw [setIntegral_const,smul_eq_mul,he] at hb
  rw [h _ (test_smooth hu v y r) (test_compact u v y hr)]
  unfold C Y at hb
  linarith

private theorem test_integral_le_variation
    {u : E → ℝ} {v : E} (hu : ContDiff ℝ 1 u)
    (hdu : ∀ z w, fderiv ℝ u z w = ⟪v,w⟫_ℝ)
    {y : E} {r A : ℝ} (hr : 0 < r)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y r → u x ∈ Icc 0 A) :
    2 * radial W u A y r - r * deriv (radial W u A y) r ≤
      surfaceVarifoldFirstVariation W (test u v y r) := by
  have hi := radial_integrable W hu.continuous (cutoff_smooth y r).continuous (cutoff_compact y hr)
  have hd := radial_integrable W hu.continuous (cutoffDeriv_cont y r) (cutoffDeriv_compact y hr)
  have hj := (continuous_surfaceVarifoldDivergence (test_smooth hu v y r)).integrable_of_hasCompactSupport
    (hasCompactSupport_surfaceVarifoldDivergence (test_compact u v y hr)) (μ := W)
  rw [(radial_hasDerivAt hu.continuous hr ha).deriv,radial_joint hu.continuous hr ha,
    ← integral_const_mul,← integral_const_mul,← integral_sub (hi.const_mul 2) (hd.const_mul r)]
  apply integral_mono_ae ((hi.const_mul 2).sub (hd.const_mul r)) hj
  have hs : ∀ᵐ q ∂W, q.1 ∈ (surfaceVarifoldMass W).support :=
    ae_of_ae_map measurable_fst.aemeasurable (Measure.support_mem_ae (μ := surfaceVarifoldMass W))
  filter_upwards [hs] with q hq
  exact le_test_divergence hu hdu y hr q (fun h ↦ (ha _ hq h).1)

private theorem radial_derivative_bound
    (h : IsWeakStaticSurfaceShrinker W)
    {u : E → ℝ} {v : E} (hu : ContDiff ℝ 1 u)
    (hdu : ∀ z w, fderiv ℝ u z w = ⟪v,w⟫_ℝ)
    {y : E} {R A D r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hA : 0 ≤ A)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y R → u x ∈ Icc 0 A)
    (hd : (surfaceVarifoldMass W).real (Metric.ball y r) ≤ D*r^2) :
    2 * radial W u A y r - r * deriv (radial W u A y) r ≤
      (‖y‖+R)/2 * (A + R*‖v‖) * D * r^3 := by
  have ha' := fun x hx h ↦ ha x hx (Metric.ball_subset_ball hrR h)
  have hR := hr.trans_le hrR
  refine (test_integral_le_variation hu hdu hr ha').trans
    ((variation_bound h hu v hr ha').trans ?_)
  have h1 : (‖y‖+r)/2 ≤ (‖y‖+R)/2 := by gcongr
  have h2 : r * (A + r*‖v‖) ≤ r * (A + R*‖v‖) := by gcongr
  exact (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) hd
    measureReal_nonneg (by positivity)).trans_eq (by ring)

private theorem radial_monotone
    (h : IsWeakStaticSurfaceShrinker W)
    {u : E → ℝ} {v : E} (hu : ContDiff ℝ 1 u)
    (hdu : ∀ z w, fderiv ℝ u z w = ⟪v,w⟫_ℝ)
    {y : E} {R A D : ℝ} (hA : 0 ≤ A)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y R → u x ∈ Icc 0 A)
    (hd : ∀ r ∈ Ioc (0:ℝ) R, (surfaceVarifoldMass W).real (Metric.ball y r) ≤ D*r^2) :
    MonotoneOn (fun r ↦ radial W u A y r / r^2 +
      (‖y‖+R)/2 * (A + R*‖v‖) * D * r) (Ioc 0 R) := by
  let M := radial W u A y
  let C := (‖y‖+R)/2 * (A + R*‖v‖) * D
  let F := fun r ↦ M r / r^2 + C*r
  have hf (r : ℝ) (hr : r ∈ Ioc (0:ℝ) R) :
      HasDerivAt F ((r * deriv M r - 2 * M r + C*r^3)/r^3) r := by
    have hm : HasDerivAt M (deriv M r) r :=
      (radial_hasDerivAt hu.continuous hr.1 (fun z hz hz' ↦
        ha z hz (Metric.ball_subset_ball hr.2 hz'))).differentiableAt.hasDerivAt
    refine ((hm.div (hasDerivAt_pow 2 r) (pow_ne_zero _ hr.1.ne')).add
      ((hasDerivAt_id r).const_mul C)).congr_deriv ?_
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    field_simp [hr.1.ne']
  apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
  · exact fun r hr ↦ (hf r hr).continuousAt.continuousWithinAt
  · exact fun r hr ↦ (hf r (interior_subset hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    have hr' : r ∈ Ioc (0:ℝ) R := interior_subset hr
    rw [(hf r hr').deriv]
    apply div_nonneg _ (pow_nonneg hr'.1.le _)
    have hh : 2*M r - r * deriv M r ≤ C*r^3 :=
      radial_derivative_bound h hu hdu hr'.1 hr'.2 hA ha (hd r hr')
    linarith

end SurfaceHeight

end LeanGeometry.Ilmanen1995
