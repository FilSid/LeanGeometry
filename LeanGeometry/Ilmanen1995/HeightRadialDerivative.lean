module

import all LeanGeometry.Ilmanen1995.SurfaceHeightCutoff
import Mathlib.MeasureTheory.Measure.Support

/-! # Testing the radial formula on a bounded weight -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

namespace SurfaceHeight

variable {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]

private noncomputable def weighted (W : Measure (SurfaceVarifoldPoint E)) (u : E → ℝ) (A : ℝ) :=
  W.withDensity (fun q ↦ ENNReal.ofReal (min (u q.1) A))

private theorem weighted_finite (u : E → ℝ) (A : ℝ) :
    IsFiniteMeasureOnCompacts (weighted W u A) := by
  constructor
  intro K hK
  rw [weighted, withDensity_apply _ hK.measurableSet]
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ ↦ ENNReal.ofReal A)
    (fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _))) ?_
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

omit [IsFiniteMeasureOnCompacts W] in
private theorem weighted_integral {u : E → ℝ} (hu : Continuous u) {A : ℝ} {y : E}
    {r : ℝ} (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y r → u x ∈ Icc 0 A)
    {f : SurfaceVarifoldPoint E → ℝ} (hf : ∀ q, q.1 ∉ Metric.ball y r → f q = 0) :
    (∫ q, f q ∂weighted W u A) = ∫ q, f q * u q.1 ∂W := by
  have hm : Measurable (fun q : SurfaceVarifoldPoint E ↦ ENNReal.ofReal (min (u q.1) A)) :=
    ((hu.measurable.comp measurable_fst).min measurable_const).ennreal_ofReal
  rw [weighted,integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hs : ∀ᵐ q ∂W, q.1 ∈ (surfaceVarifoldMass W).support :=
    ae_of_ae_map measurable_fst.aemeasurable (Measure.support_mem_ae (μ := surfaceVarifoldMass W))
  apply integral_congr_ae
  filter_upwards [hs] with q hq
  rw [smul_eq_mul]
  by_cases h : q.1 ∈ Metric.ball y r
  · rw [min_eq_left (ha _ hq h).2,ENNReal.toReal_ofReal (ha _ hq h).1,mul_comm]
  · simp [hf q h]

private noncomputable def cutoffDeriv (y : E) (r : ℝ) (x : E) : ℝ :=
  -(2 / r) * (‖x-y‖^2/r^2) * deriv profile (‖x-y‖^2/r^2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem cutoffDeriv_cont (y : E) (r : ℝ) :
    Continuous (cutoffDeriv y r) :=
  (continuous_const.mul (contDiff_ratio y r).continuous).mul
    (smooth_profile.continuous_deriv_one.comp (contDiff_ratio y r).continuous)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem cutoffDeriv_zero {y x : E} {r : ℝ} (hr : 0 < r)
    (hx : x ∉ Metric.ball y r) : cutoffDeriv y r x = 0 := by
  simp [cutoffDeriv,(profile_deriv _).deriv,max_eq_left (sub_nonpos.mpr (ratio_ge_one hr hx))]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem cutoffDeriv_compact (y : E) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (cutoffDeriv y r) :=
  (isCompact_closedBall y r).of_isClosed_subset isClosed_closure <|
    closure_minimal (fun _ hx ↦ Metric.ball_subset_closedBall
      (by_contra fun h ↦ hx (cutoffDeriv_zero hr h))) Metric.isClosed_closedBall

private noncomputable def radial (W : Measure (SurfaceVarifoldPoint E)) (u : E → ℝ)
    (A : ℝ) (y : E) := weakShrinkerRadialCutoffMass (weighted W u A) y profile

omit [IsFiniteMeasureOnCompacts W] in
private theorem radial_eq {u : E → ℝ} (hu : Continuous u) {A : ℝ} {y : E}
    {r : ℝ} (hr : 0 < r)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y r → u x ∈ Icc 0 A) :
    radial W u A y r = ∫ x, surfaceHeightCutoff y r x * u x ∂surfaceVarifoldMass W := by
  rw [surfaceVarifoldMass, integral_map measurable_fst.aemeasurable
    (show Continuous (fun x ↦ surfaceHeightCutoff y r x * u x) from
      (cutoff_smooth y r).continuous.mul hu).aestronglyMeasurable]
  exact weighted_integral hu ha (fun q h ↦ cutoff_zero hr h)

private theorem radial_hasDerivAt {u : E → ℝ} (hu : Continuous u) {A : ℝ} {y : E}
    {r : ℝ} (hr : 0 < r)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y r → u x ∈ Icc 0 A) :
    HasDerivAt (radial W u A y) (∫ q, cutoffDeriv y r q.1 * u q.1 ∂W) r := by
  let : IsFiniteMeasureOnCompacts (weighted W u A) := weighted_finite u A
  apply (hasDerivAt_weakShrinkerRadialCutoffMass (weighted W u A) y smooth_profile
    (fun _ h ↦ profile_zero h) hr).congr_deriv
  exact weighted_integral hu ha (fun q h ↦ cutoffDeriv_zero hr h)

omit [IsFiniteMeasureOnCompacts W] in
private theorem radial_joint {u : E → ℝ} (hu : Continuous u) {A : ℝ} {y : E}
    {r : ℝ} (hr : 0 < r)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y r → u x ∈ Icc 0 A) :
    radial W u A y r = ∫ q, surfaceHeightCutoff y r q.1 * u q.1 ∂W :=
  weighted_integral hu ha (fun _ h ↦ cutoff_zero hr h)

private theorem radial_integrable (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    {u f : E → ℝ} (hu : Continuous u) (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun q ↦ f q.1 * u q.1) W := by
  let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hi : Integrable (f * u) (surfaceVarifoldMass W) :=
    (hf.mul hu).integrable_of_hasCompactSupport hc.mul_right
  exact hi.comp_measurable measurable_fst

end SurfaceHeight

end LeanGeometry.Ilmanen1995
