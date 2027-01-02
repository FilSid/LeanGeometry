module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Complex.Poisson.Series
import TauCeti.Analysis.Complex.Pompeiu.Holder.Higher
import TauCeti.Analysis.Complex.Pompeiu.Holder.Operator
import TauCeti.Analysis.Complex.Pompeiu.Weak
import TauCeti.Analysis.Complex.Wirtinger.Green
import TauCeti.Analysis.Complex.Wirtinger.Regularity
import TauCeti.Analysis.Complex.Wirtinger.Weak
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.CriticalSobolev
import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.Removable
import TauCeti.MeasureTheory.Integral.PolarCoord

/-! # Gulliver's removable singularity theorem for conformal self-shrinkers

This module proves Gulliver's removable singularity theorem [G2] across an isolated puncture
`0 ∈ ball (0 : ℂ) 1` for a map `F : ℂ → E` into a finite-dimensional real inner product space `E`
that is continuous on `ball (0 : ℂ) 1`, smooth and conformal (`‖∂₁ F‖ = ‖∂₂ F‖` and
`⟪∂₁ F, ∂₂ F⟫_ℝ = 0`) on `ball (0 : ℂ) 1 \ {0}`, has finite Dirichlet energy on
`ball (0 : ℂ) (3 / 4)`, and solves on `ball (0 : ℂ) 1 \ {0}` the denominator-free parametrized
self-shrinker equation (5):

`Δ F z + (1 / 2 : ℝ) • (‖∂₁ F z‖ ^ 2 • F z - ⟪F z, ∂₁ F z⟫_ℝ • ∂₁ F z - ⟪F z, ∂₂ F z⟫_ℝ • ∂₂ F z) = 0`.
-/

namespace LeanGeometry.Ilmanen1995

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Real

/-! ## Section 1: Conformal algebra and quadratic PDE bounds -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The right-hand side `-(1 / 2) • (‖∂₁ F‖² • F - ⟪F, ∂₁ F⟫ • ∂₁ F - ⟪F, ∂₂ F⟫ • ∂₂ F)` of the
denominator-free conformal self-shrinker equation `Δ F = shrinkerRHS F`. -/
@[expose] public noncomputable def shrinkerRHS (F : ℂ → E) (z : ℂ) : E :=
  -(1 / 2 : ℝ) • (‖fderiv ℝ F z 1‖ ^ 2 • F z -
    ⟪F z, fderiv ℝ F z 1⟫_ℝ • fderiv ℝ F z 1 -
    ⟪F z, fderiv ℝ F z I⟫_ℝ • fderiv ℝ F z I)

/-- The pointwise Dirichlet energy density `‖∂₁ F z‖² + ‖∂₂ F z‖²`. -/
@[expose] public noncomputable def conformalEnergyDensity (F : ℂ → E) (z : ℂ) : ℝ :=
  ‖fderiv ℝ F z 1‖ ^ 2 + ‖fderiv ℝ F z I‖ ^ 2

/-- For a conformal linear map `L : ℂ →L[ℝ] E`, the operator norm equals `‖L 1‖`. -/
public theorem norm_clm_eq_norm_one_of_conformal {L : ℂ →L[ℝ] E}
    (hnorm : ‖L 1‖ = ‖L I‖) (horth : ⟪L 1, L I⟫_ℝ = 0) :
    ‖L‖ = ‖L 1‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg _) fun v ↦ ?_
    have hv : v = v.re • (1 : ℂ) + v.im • I := by
      apply Complex.ext <;> simp
    have hLv : L v = v.re • L 1 + v.im • L I := by
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
    have hsq : ‖L v‖ ^ 2 = (‖L 1‖ * ‖v‖) ^ 2 := by
      rw [hLv, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        horth, mul_zero, mul_zero, mul_zero, add_zero, ← hnorm, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, mul_pow, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      ring
    nlinarith [norm_nonneg (L v), norm_nonneg (L 1), norm_nonneg v,
      mul_nonneg (norm_nonneg (L 1)) (norm_nonneg v)]
  · calc ‖L 1‖ ≤ ‖L‖ * ‖(1 : ℂ)‖ := L.le_opNorm 1
      _ = ‖L‖ := by simp

/-- The orthogonal normal component scaled by `‖d₁‖²` satisfies the Pythagoras bound
`‖‖d₁‖² • v - ⟪v, d₁⟫ • d₁ - ⟪v, d₂⟫ • d₂‖ ≤ ‖d₁‖² * ‖v‖`. -/
public theorem norm_scaled_perp_le_of_conformal {v d₁ d₂ : E}
    (hnorm : ‖d₁‖ = ‖d₂‖) (horth : ⟪d₁, d₂⟫_ℝ = 0) :
    ‖‖d₁‖ ^ 2 • v - ⟪v, d₁⟫_ℝ • d₁ - ⟪v, d₂⟫_ℝ • d₂‖ ≤ ‖d₁‖ ^ 2 * ‖v‖ := by
  have hsq : ‖‖d₁‖ ^ 2 • v - ⟪v, d₁⟫_ℝ • d₁ - ⟪v, d₂⟫_ℝ • d₂‖ ^ 2 =
      (‖d₁‖ ^ 2 * ‖v‖) ^ 2 - ‖d₁‖ ^ 2 * ⟪v, d₁⟫_ℝ ^ 2 - ‖d₁‖ ^ 2 * ⟪v, d₂⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_sub_left, real_inner_smul_left, real_inner_smul_right,
      horth, mul_zero, sub_zero, ← hnorm]
    ring
  have hle : ‖‖d₁‖ ^ 2 • v - ⟪v, d₁⟫_ℝ • d₁ - ⟪v, d₂⟫_ℝ • d₂‖ ^ 2 ≤ (‖d₁‖ ^ 2 * ‖v‖) ^ 2 := by
    rw [hsq]
    have : 0 ≤ ‖d₁‖ ^ 2 * ⟪v, d₁⟫_ℝ ^ 2 := by positivity
    have : 0 ≤ ‖d₁‖ ^ 2 * ⟪v, d₂⟫_ℝ ^ 2 := by positivity
    linarith
  nlinarith [norm_nonneg (‖d₁‖ ^ 2 • v - ⟪v, d₁⟫_ℝ • d₁ - ⟪v, d₂⟫_ℝ • d₂),
    mul_nonneg (sq_nonneg ‖d₁‖) (norm_nonneg v)]

/-- Pointwise quadratic gradient bound on `shrinkerRHS F z` for a conformal map. -/
public theorem norm_shrinkerRHS_le_of_conformal {F : ℂ → E} {z : ℂ}
    (hnorm : ‖fderiv ℝ F z 1‖ = ‖fderiv ℝ F z I‖)
    (horth : ⟪fderiv ℝ F z 1, fderiv ℝ F z I⟫_ℝ = 0) :
    ‖shrinkerRHS F z‖ ≤ (‖F z‖ / 2) * ‖fderiv ℝ F z‖ ^ 2 := by
  rw [shrinkerRHS, norm_smul, Real.norm_eq_abs, norm_clm_eq_norm_one_of_conformal hnorm horth]
  have hperp := norm_scaled_perp_le_of_conformal (v := F z) hnorm horth
  have habs : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [habs]
  nlinarith

/-- For a conformal map, `‖∂₁ F z‖² + ‖∂₂ F z‖² = 2 * ‖fderiv ℝ F z‖²`. -/
public theorem conformalEnergyDensity_eq_two_mul_norm_sq {F : ℂ → E} {z : ℂ}
    (hnorm : ‖fderiv ℝ F z 1‖ = ‖fderiv ℝ F z I‖)
    (horth : ⟪fderiv ℝ F z 1, fderiv ℝ F z I⟫_ℝ = 0) :
    conformalEnergyDensity F z = 2 * ‖fderiv ℝ F z‖ ^ 2 := by
  rw [conformalEnergyDensity, ← hnorm, norm_clm_eq_norm_one_of_conformal hnorm horth]
  ring

end Definitions

/-! ## Section 2: Logarithmic cutoff and vanishing capacity of a point in `ℂ` -/

section LogarithmicCutoff

/-- Smooth logarithmic cutoff equal to `0` on `closedBall 0 ε`, equal to `1` outside
`ball 0 √ε`, taking values in `[0, 1]`, with Dirichlet energy `O(1 / (-log ε)) → 0` as `ε → 0⁺`. -/
private noncomputable def logCutoff (ε : ℝ) (z : ℂ) : ℝ :=
  if z = 0 then 0
  else Real.smoothTransition ((Real.log ‖z‖ - Real.log ε) / (-Real.log ε / 2))

private theorem logCutoff_nonneg (ε : ℝ) (z : ℂ) : 0 ≤ logCutoff ε z := by
  unfold logCutoff
  split_ifs
  · exact le_rfl
  · exact Real.smoothTransition.nonneg _

private theorem logCutoff_le_one (ε : ℝ) (z : ℂ) : logCutoff ε z ≤ 1 := by
  unfold logCutoff
  split_ifs
  · exact zero_le_one
  · exact Real.smoothTransition.le_one _

private theorem logCutoff_eq_zero_of_norm_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {z : ℂ} (hz : ‖z‖ ≤ ε) : logCutoff ε z = 0 := by
  unfold logCutoff
  split_ifs with hz0
  · rfl
  · apply Real.smoothTransition.zero_of_nonpos
    have hdenom : 0 < -Real.log ε / 2 := by linarith [Real.log_neg hε hε1]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Real.log_le_log (norm_pos_iff.mpr hz0) hz)) hdenom.le

private theorem logCutoff_eq_one_of_sqrt_le_norm {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {z : ℂ} (hz : Real.sqrt ε ≤ ‖z‖) : logCutoff ε z = 1 := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((Real.sqrt_pos.mpr hε).trans_le hz)
  unfold logCutoff
  rw [ite_eq_right hz0]
  apply Real.smoothTransition.one_of_one_le
  have hlog_neg : Real.log ε < 0 := Real.log_neg hε hε1
  have hdenom : 0 < -Real.log ε / 2 := by linarith
  rw [le_div_iff₀ hdenom]
  have hls : Real.log (Real.sqrt ε) = Real.log ε / 2 := Real.log_sqrt hε.le
  have hle : Real.log (Real.sqrt ε) ≤ Real.log ‖z‖ :=
    Real.log_le_log (Real.sqrt_pos.mpr hε) hz
  linarith

private theorem contDiffAt_log_norm {z : ℂ} (hz0 : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ ↦ Real.log ‖w‖) z := by
  have hsq : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ‖w‖ ^ 2) z := by
    have : (fun w : ℂ ↦ ‖w‖ ^ 2) = fun w ↦ w.re ^ 2 + w.im ^ 2 := by
      ext w; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [this]
    exact (Complex.reCLM.contDiff.contDiffAt.pow 2).add
      (Complex.imCLM.contDiff.contDiffAt.pow 2)
  have hpos : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz0)
  have heq : (fun w : ℂ ↦ Real.log ‖w‖) = fun w ↦ Real.log (‖w‖ ^ 2) / 2 := by
    ext w; rw [Real.log_pow]; ring
  rw [heq]
  exact (hsq.log hpos).div_const 2

private theorem contDiff_logCutoff {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ContDiff ℝ ∞ (logCutoff ε) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : ‖z‖ < ε
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (by simpa [mem_ball, dist_zero_right] using hz : z ∈ ball (0 : ℂ) ε)] with w hw
    exact logCutoff_eq_zero_of_norm_le hε hε1 (by simpa [mem_ball, dist_zero_right] using hw : ‖w‖ < ε).le
  · have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h, hε])
    have harg : ContDiffAt ℝ ∞
        (fun w : ℂ ↦ (Real.log ‖w‖ - Real.log ε) / (-Real.log ε / 2)) z :=
      ((contDiffAt_log_norm hz0).sub contDiffAt_const).div_const _
    refine (Real.smoothTransition.contDiff.contDiffAt.comp z harg).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    simp [logCutoff, hw]

private theorem norm_fderiv_log_norm_le {z : ℂ} (hz : z ≠ 0) :
    ‖fderiv ℝ (fun w : ℂ ↦ Real.log ‖w‖) z‖ ≤ ‖z‖⁻¹ := by
  have heq : (fun w : ℂ ↦ Real.log ‖w‖) = fun w ↦ Real.log (‖w‖ ^ 2) / 2 := by
    ext w; rw [Real.log_pow]; ring
  rw [heq]
  have hsq_eq : (fun w : ℂ ↦ ‖w‖ ^ 2) = fun w : ℂ ↦ ⟪w, w⟫_ℝ := by
    ext w; exact (real_inner_self_eq_norm_sq w).symm
  have hd_sq : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
    rw [hsq_eq]
    have h := (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
    refine h.congr_fderiv ?_
    ext v
    simp [real_inner_comm, two_mul]
  have hpos : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hd : HasFDerivAt (fun w : ℂ ↦ Real.log (‖w‖ ^ 2) / 2)
      ((‖z‖ ^ 2)⁻¹ • innerSL ℝ z) z := by
    have h1 := ((hd_sq.log hpos).const_mul (2 : ℝ)⁻¹)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by ring)).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    ring
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [smul_apply, innerSL_apply_apply, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  have hcs : |⟪z, v⟫_ℝ| ≤ ‖z‖ * ‖v‖ := abs_real_inner_le_norm z v
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  calc (‖z‖ ^ 2)⁻¹ * |⟪z, v⟫_ℝ|
      ≤ (‖z‖ ^ 2)⁻¹ * (‖z‖ * ‖v‖) := by gcongr
    _ = ‖z‖⁻¹ * ‖v‖ := by field_simp [hnz.ne']

private theorem exists_bound_deriv_smoothTransition :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ K := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  have hsupp : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht ↦ ?_
    by_contra hnot
    simp only [mem_Icc, not_and_or, not_le] at hnot
    apply ht
    rcases hnot with hlt | hgt
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
        exact Real.smoothTransition.zero_of_nonpos hs.le
      rw [hev.deriv_eq, deriv_const]
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
        exact Real.smoothTransition.one_of_one_le hs.le
      rw [hev.deriv_eq, deriv_const]
  obtain ⟨K, hK⟩ := hcont.bounded_above_of_compact_support hsupp
  exact ⟨max K 0, le_max_right _ _, fun t ↦ (hK t).trans (le_max_left _ _)⟩

private theorem norm_fderiv_logCutoff_le {ε K : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hK : ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ K) (z : ℂ) :
    ‖fderiv ℝ (logCutoff ε) z‖ ≤
      if ε ≤ ‖z‖ ∧ ‖z‖ ≤ Real.sqrt ε then
        (2 * K / (-Real.log ε)) * ‖z‖⁻¹
      else 0 := by
  split_ifs with hz
  · have hz0 : z ≠ 0 := norm_pos_iff.mp (hε.trans_le hz.1)
    have hlog_neg : Real.log ε < 0 := Real.log_neg hε hε1
    have hdenom : 0 < -Real.log ε / 2 := by linarith
    let arg : ℂ → ℝ := fun w ↦ (Real.log ‖w‖ - Real.log ε) / (-Real.log ε / 2)
    have hlog_d : DifferentiableAt ℝ (fun w : ℂ ↦ Real.log ‖w‖) z :=
      (contDiffAt_log_norm hz0).differentiableAt (by simp)
    have harg_d : DifferentiableAt ℝ arg z := by
      have : arg = fun w ↦ (-Real.log ε / 2)⁻¹ * (Real.log ‖w‖ - Real.log ε) := by
        ext w; dsimp [arg]; ring
      rw [this]
      exact (hlog_d.sub_const _).const_mul _
    have hst_d : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (arg z)) (arg z) :=
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt
    have hev : logCutoff ε =ᶠ[𝓝 z] (Real.smoothTransition ∘ arg) := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      simp [logCutoff, hw, arg]
    rw [hev.fderiv_eq, (hst_d.comp_hasFDerivAt z harg_d.hasFDerivAt).fderiv, norm_smul]
    have harg_f : fderiv ℝ arg z = (-Real.log ε / 2)⁻¹ • fderiv ℝ (fun w : ℂ ↦ Real.log ‖w‖) z := by
      have : arg = fun w ↦ (-Real.log ε / 2)⁻¹ * (Real.log ‖w‖ - Real.log ε) := by
        ext w; dsimp [arg]; ring
      rw [this, fderiv_const_mul (hlog_d.sub_const _), fderiv_sub_const]
    rw [harg_f, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdenom.le)]
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
    have hln := norm_fderiv_log_norm_le hz0
    have hmul : ‖deriv Real.smoothTransition (arg z)‖ *
        ((-Real.log ε / 2)⁻¹ * ‖fderiv ℝ (fun w : ℂ ↦ Real.log ‖w‖) z‖) ≤
        K * ((-Real.log ε / 2)⁻¹ * ‖z‖⁻¹) := by
      gcongr
      exact hK (arg z)
    refine hmul.trans_eq ?_
    field_simp [hdenom.ne', hlog_neg.ne]
  · simp only [not_and_or, not_le] at hz
    rcases hz with hlt | hgt
    · have hev : logCutoff ε =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds
          (by simpa [mem_ball, dist_zero_right] using hlt : z ∈ ball (0 : ℂ) ε)] with w hw
        exact logCutoff_eq_zero_of_norm_le hε hε1 (by simpa [mem_ball, dist_zero_right] using hw : ‖w‖ < ε).le
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
    · have hev : logCutoff ε =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hgt] with w hw
        exact logCutoff_eq_one_of_sqrt_le_norm hε hε1 (le_of_lt hw)
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]

private theorem integral_annulus_inv_norm_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ z in {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}, (‖z‖ ^ 2)⁻¹ = 2 * Real.pi * (Real.log b - Real.log a) := by
  have h := Complex.integral_comp_polarCoord_symm_Icc (b := b) (fun z : ℂ ↦ (‖z‖ ^ 2)⁻¹) 0 ha.le
  simp only [sub_zero, zero_add] at h
  rw [← h, Icc_prod_eq, Measure.volume_eq_prod]
  have hcont_pc : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    have : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) = fun p ↦ (0 : ℂ) + Complex.polarCoord.symm p := by
      ext p; simp
    rw [this]
    exact (TauCeti.contDiff_add_polarCoord_symm (n := 0) 0).continuous
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 • (‖Complex.polarCoord.symm p‖ ^ 2)⁻¹)
      (Icc a b ×ˢ Icc (-Real.pi) Real.pi) := by
    refine ContinuousOn.smul continuous_fst.continuousOn ?_
    refine ContinuousOn.inv₀ ?_ ?_
    · exact (hcont_pc.norm.pow 2).continuousOn
    · rintro ⟨r, θ⟩ ⟨hr, _⟩
      rw [Complex.norm_polarCoord_symm, abs_of_pos (ha.trans_le hr.1)]
      exact pow_ne_zero 2 (ha.trans_le hr.1).ne'
  rw [setIntegral_prod _ (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
  have hsimp : EqOn
      (fun r : ℝ ↦ ∫ θ in Icc (-Real.pi) Real.pi, r • (‖Complex.polarCoord.symm (r, θ)‖ ^ 2)⁻¹)
      (fun r : ℝ ↦ (2 * Real.pi) * r⁻¹) (Icc a b) := by
    intro r hr
    have hr_pos : 0 < r := ha.trans_le hr.1
    have hconst : ∀ θ : ℝ, r • (‖Complex.polarCoord.symm (r, θ)‖ ^ 2)⁻¹ = r⁻¹ := by
      intro θ
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr_pos, smul_eq_mul]
      field_simp [hr_pos.ne']
    simp_rw [hconst]
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith [Real.pi_pos])]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc hsimp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
    integral_inv_of_pos ha (ha.trans_le hab), Real.log_div (ha.trans_le hab).ne' ha.ne']

private theorem integrableOn_norm_sq_fderiv_logCutoff {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (logCutoff ε) z‖ ^ 2) univ := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_deriv_smoothTransition
  have hcont : Continuous (fun z : ℂ ↦ ‖fderiv ℝ (logCutoff ε) z‖ ^ 2) :=
    ((contDiff_logCutoff hε hε1).continuous_fderiv (by simp)).norm.pow 2
  have hsupp : HasCompactSupport (fun z : ℂ ↦ ‖fderiv ℝ (logCutoff ε) z‖ ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (Real.sqrt ε))
      fun z hz ↦ ?_
    by_contra hnot
    have hgt : Real.sqrt ε < ‖z‖ := by
      simpa [mem_closedBall, dist_zero_right, not_le] using hnot
    have hle := norm_fderiv_logCutoff_le hε hε1 hK z
    rw [ite_eq_right (fun h ↦ not_lt.mpr h.2 hgt)] at hle
    have : ‖fderiv ℝ (logCutoff ε) z‖ = 0 := le_antisymm hle (norm_nonneg _)
    exact hz (by simp [this])
  exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn

private theorem integral_norm_sq_fderiv_logCutoff_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∫ z : ℂ, ‖fderiv ℝ (logCutoff ε) z‖ ^ 2 ≤ C / (-Real.log ε) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_deriv_smoothTransition
  refine ⟨4 * Real.pi * K ^ 2, by positivity, fun {ε} hε hε1 ↦ ?_⟩
  let A : Set ℂ := {z : ℂ | ε ≤ ‖z‖ ∧ ‖z‖ ≤ Real.sqrt ε}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hlog_neg : Real.log ε < 0 := Real.log_neg hε hε1
  have hdom_int : Integrable (A.indicator (fun z : ℂ ↦ (2 * K / (-Real.log ε)) ^ 2 * (‖z‖ ^ 2)⁻¹)) := by
    refine IntegrableOn.integrable_indicator ?_ hA_meas
    refine ContinuousOn.integrableOn_compact ?_ ?_
    · refine (isCompact_closedBall (0 : ℂ) (Real.sqrt ε)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) fun z hz ↦ ?_
      simpa [mem_closedBall, dist_zero_right] using hz.2
    · refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.inv₀ (continuous_norm.pow 2).continuousOn fun z hz ↦ ?_
      exact pow_ne_zero 2 (hε.trans_le hz.1).ne'
  have hpt : ∀ z : ℂ, ‖fderiv ℝ (logCutoff ε) z‖ ^ 2 ≤
      A.indicator (fun z : ℂ ↦ (2 * K / (-Real.log ε)) ^ 2 * (‖z‖ ^ 2)⁻¹) z := by
    intro z
    have hle := norm_fderiv_logCutoff_le hε hε1 hK z
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz]
      have hz' : ε ≤ ‖z‖ ∧ ‖z‖ ≤ Real.sqrt ε := hz
      rw [ite_eq_left hz'] at hle
      calc ‖fderiv ℝ (logCutoff ε) z‖ ^ 2
          ≤ ((2 * K / (-Real.log ε)) * ‖z‖⁻¹) ^ 2 := by gcongr
        _ = (2 * K / (-Real.log ε)) ^ 2 * (‖z‖ ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
    · rw [indicator_of_notMem hz]
      have hz' : ¬ (ε ≤ ‖z‖ ∧ ‖z‖ ≤ Real.sqrt ε) := hz
      rw [ite_eq_right hz'] at hle
      have : ‖fderiv ℝ (logCutoff ε) z‖ = 0 := le_antisymm hle (norm_nonneg _)
      simp [this]
  have hε_le_sqrt : ε ≤ Real.sqrt ε := by
    have : ε ^ 2 ≤ ε := by nlinarith
    calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
      _ ≤ Real.sqrt ε := Real.sqrt_le_sqrt this
  calc ∫ z : ℂ, ‖fderiv ℝ (logCutoff ε) z‖ ^ 2
      ≤ ∫ z : ℂ, A.indicator (fun z : ℂ ↦ (2 * K / (-Real.log ε)) ^ 2 * (‖z‖ ^ 2)⁻¹) z :=
        integral_mono (integrableOn_univ.mp (integrableOn_norm_sq_fderiv_logCutoff hε hε1))
          hdom_int hpt
    _ = ∫ z in A, (2 * K / (-Real.log ε)) ^ 2 * (‖z‖ ^ 2)⁻¹ := integral_indicator hA_meas
    _ = (2 * K / (-Real.log ε)) ^ 2 * ∫ z in A, (‖z‖ ^ 2)⁻¹ := integral_const_mul _ _
    _ = (2 * K / (-Real.log ε)) ^ 2 * (2 * Real.pi * (Real.log (Real.sqrt ε) - Real.log ε)) := by
        rw [integral_annulus_inv_norm_sq hε hε_le_sqrt]
    _ = 4 * Real.pi * K ^ 2 / (-Real.log ε) := by
        rw [Real.log_sqrt hε.le]
        field_simp [hlog_neg.ne]
        ring

private theorem tendsto_integral_norm_sq_fderiv_logCutoff :
    Tendsto (fun ε : ℝ ↦ ∫ z : ℂ, ‖fderiv ℝ (logCutoff ε) z‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := integral_norm_sq_fderiv_logCutoff_le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h := fun ε ↦ C / (-Real.log ε)) ?_ ?_ ?_
  · have hlog : Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    exact tendsto_const_nhds.div_atTop hlog
  · exact Eventually.of_forall fun ε ↦ integral_nonneg fun z ↦ sq_nonneg _
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    exact hC hε.1 hε.2

end LogarithmicCutoff

/-! ## Section 3: Green's first identity on a disc (smooth and punctured) -/

section GreenFirstIdentity

private theorem conjWirtingerDeriv_ofReal_mul_grad {u v : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 1 v z) :
    (conjWirtingerDeriv (fun w ↦ (v w : ℂ) *
      ((fderiv ℝ u w 1 : ℂ) - I * (fderiv ℝ u w I : ℂ))) z 1).re =
      (fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I + v z * Δ u z) / 2 := by
  let g : ℂ → ℂ := fun w ↦ (fderiv ℝ u w 1 : ℂ) - I * (fderiv ℝ u w I : ℂ)
  have hdu1 : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ u w 1) z :=
    (hu.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hduI : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ u w I) z :=
    (hu.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hg_cd : ContDiffAt ℝ 1 g z :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z hdu1).sub
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z hduI))
  have hvc_cd : ContDiffAt ℝ 1 (fun w ↦ (v w : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hv
  have hd_u1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ u w 1) z := hdu1.differentiableAt one_ne_zero
  have hd_uI : DifferentiableAt ℝ (fun w ↦ fderiv ℝ u w I) z := hduI.differentiableAt one_ne_zero
  have hd_v : DifferentiableAt ℝ v z := hv.differentiableAt one_ne_zero
  have hdg : DifferentiableAt ℝ g z := hg_cd.differentiableAt one_ne_zero
  have hdv : DifferentiableAt ℝ (fun w ↦ (v w : ℂ)) z := hvc_cd.differentiableAt one_ne_zero
  have hprod : conjWirtingerDeriv (fun w ↦ (v w : ℂ) * g w) z 1 =
      (v z : ℂ) * conjWirtingerDeriv g z 1 + conjWirtingerDeriv (fun w ↦ (v w : ℂ)) z 1 * g z := by
    simpa [smul_eq_mul] using conjWirtingerDeriv_smul_apply hdv hdg 1
  rw [hprod]
  have hf_ofReal (f : ℂ → ℝ) (hf : DifferentiableAt ℝ f z) (a : ℂ) :
      fderiv ℝ (fun w ↦ (f w : ℂ)) z a = (fderiv ℝ f z a : ℂ) := by
    have := (Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
    exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L a) this
  have hdg_apply (a : ℂ) : fderiv ℝ g z a =
      (fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z a : ℂ) -
        I * (fderiv ℝ (fun w ↦ fderiv ℝ u w I) z a : ℂ) := by
    have h1 := ((Complex.ofRealCLM.hasFDerivAt.comp z hd_u1.hasFDerivAt).sub
      ((Complex.ofRealCLM.hasFDerivAt.comp z hd_uI.hasFDerivAt).const_mul I)).fderiv
    exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L a) h1
  have hΔ : Δ u z = fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ u w I) z I :=
    laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      ((hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero)
  simp only [conjWirtingerDeriv_apply, smul_eq_mul, mul_one,
    hdg_apply, hf_ofReal v hd_v, hΔ, g]
  simp only [add_re, sub_re, add_im, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    inv_re, inv_im, re_ofNat, im_ofNat, normSq_ofNat]
  ring

private theorem green_first_identity_ball {u v : ℂ → ℝ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hu : ∀ z ∈ closedBall c r, ContDiffAt ℝ 2 u z)
    (hv : ∀ z ∈ closedBall c r, ContDiffAt ℝ 1 v z) :
    ∫ z in ball c r,
        (fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I + v z * Δ u z) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        v (circleMap c r θ) * fderiv ℝ u (circleMap c r θ) (Complex.exp (θ * I)) * r := by
  let h : ℂ → ℂ := fun w ↦ (v w : ℂ) * ((fderiv ℝ u w 1 : ℂ) - I * (fderiv ℝ u w I : ℂ))
  have hh : ∀ z ∈ closedBall c r, ContDiffAt ℝ 1 h z := by
    intro z hz
    have hdu1 : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ u w 1) z :=
      ((hu z hz).fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have hduI : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ u w I) z :=
      ((hu z hz).fderiv_right (by norm_num)).clm_apply contDiffAt_const
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (hv z hz)).mul
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp z hdu1).sub
        (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z hduI)))
  have hstokes := TauCeti.integral_ball_conjWirtingerDeriv_eq_circleIntegral hr hh
  have hre := congrArg Complex.re hstokes
  have hint_lhs : IntegrableOn (fun z ↦ conjWirtingerDeriv h z 1) (ball c r) := by
    refine (continuousOn_of_forall_continuousAt fun z hz ↦ ?_).integrableOn_compact
      (isCompact_closedBall c r) |>.mono_set ball_subset_closedBall
    exact ((hh z hz).conjWirtingerDeriv_apply (m := 0) (by simp) 1).continuousAt
  rw [show (∫ z in ball c r, conjWirtingerDeriv h z 1).re =
      ∫ z in ball c r, (conjWirtingerDeriv h z 1).re from
      (Complex.reCLM.integral_comp_comm hint_lhs).symm] at hre
  have hlhs_eq : ∫ z in ball c r, (conjWirtingerDeriv h z 1).re =
      (1 / 2 : ℝ) * ∫ z in ball c r,
        (fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I + v z * Δ u z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    have hhz := conjWirtingerDeriv_ofReal_mul_grad (hu z (ball_subset_closedBall hz))
      (hv z (ball_subset_closedBall hz))
    change (conjWirtingerDeriv h z 1).re = _ at hhz
    linarith
  have hcirc_eq : ((2 * I)⁻¹ • ∮ z in C(c, r), h z).re =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        v (circleMap c r θ) * fderiv ℝ u (circleMap c r θ) (Complex.exp (θ * I)) * r := by
    have hcont_c : ContinuousOn h (sphere c |r|) := by
      rw [abs_of_nonneg hr]
      exact continuousOn_of_forall_continuousAt fun z hz ↦
        (hh z (sphere_subset_closedBall hz)).continuousAt
    rw [circleIntegral, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    have hint_θ : IntervalIntegrable (fun θ : ℝ ↦ (2 * I)⁻¹ * (deriv (circleMap c r) θ • h (circleMap c r θ)))
        volume 0 (2 * Real.pi) := by
      refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
      have h1 : Continuous (deriv (circleMap c r)) := by
        have heq : deriv (circleMap c r) = fun θ ↦ circleMap 0 r θ * I :=
          funext fun θ ↦ deriv_circleMap c r θ
        rw [heq]
        exact (continuous_circleMap 0 r).mul continuous_const
      have h2 : Continuous (fun θ : ℝ ↦ h (circleMap c r θ)) :=
        hcont_c.comp_continuous (continuous_circleMap c r) fun θ ↦ by
          simp [mem_sphere_iff_norm, abs_of_nonneg hr]
      exact continuous_const.mul (h1.smul h2)
    rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (2 * I)⁻¹ * (deriv (circleMap c r) θ • h (circleMap c r θ))).re =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((2 * I)⁻¹ * (deriv (circleMap c r) θ • h (circleMap c r θ))).re from
        (Complex.reCLM.intervalIntegral_comp_comm hint_θ).symm]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hz_mem : circleMap c r θ ∈ closedBall c r := by
      rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hr]
    have hdu_diff : DifferentiableAt ℝ u (circleMap c r θ) :=
      (hu _ hz_mem).differentiableAt (by norm_num)
    have hfd_exp : fderiv ℝ u (circleMap c r θ) (Complex.exp (θ * I)) =
        Real.cos θ * fderiv ℝ u (circleMap c r θ) 1 +
          Real.sin θ * fderiv ℝ u (circleMap c r θ) I := by
      have he : Complex.exp (θ * I) = Real.cos θ • (1 : ℂ) + Real.sin θ • I := by
        simp [Complex.exp_mul_I, real_smul]
      rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hd_cm : deriv (circleMap c r) θ = r * Complex.exp (θ * I) * I := by
      simp [deriv_circleMap, circleMap]
    rw [hd_cm, smul_eq_mul, hfd_exp]
    have hcancel : (2 * I)⁻¹ * ((r : ℂ) * Complex.exp (θ * I) * I) =
        (r / 2 : ℂ) * Complex.exp (θ * I) := by
      field_simp [I_ne_zero]
    rw [← mul_assoc, hcancel]
    simp only [h, Complex.exp_mul_I, mul_re, mul_im, add_re, add_im, sub_re, sub_im,
      div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im, I_re, I_im,
      cos_ofReal_re, cos_ofReal_im, sin_ofReal_re, sin_ofReal_im]
    ring
  rw [hlhs_eq, hcirc_eq] at hre
  linarith

end GreenFirstIdentity

/-! ## Section 4: Fourier series representation and energy bound for the planar Poisson integral -/

section PoissonFourier

private theorem norm_fourier_coe_eq_one (n : ℤ) (θ : ℝ) :
    ‖fourier n (θ : AddCircle (2 * Real.pi))‖ = 1 := by
  rw [fourier_coe_apply, Complex.norm_exp]
  have hre : (2 * Real.pi * I * (n : ℂ) * (θ : ℂ) / ((2 * Real.pi : ℝ) : ℂ)).re = 0 := by
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
    have heq : 2 * (Real.pi : ℂ) * I * (n : ℂ) * (θ : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        (((n : ℝ) * θ : ℝ) : ℂ) * I := by
      push_cast; field_simp [Real.pi_ne_zero]
    rw [heq]
    simp
  rw [hre, Real.exp_zero]

private theorem continuous_fourier_coe (n : ℤ) :
    Continuous (fun θ : ℝ ↦ fourier n (θ : AddCircle (2 * Real.pi))) :=
  (fourier n).continuous.comp (continuous_quotient_mk' : Continuous (fun θ : ℝ ↦ (θ : AddCircle (2 * Real.pi))))

private theorem abs_intCast_add_one (n : ℕ) : |((n + 1 : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
  have h : (0 : ℝ) ≤ ((n + 1 : ℤ) : ℝ) := by exact_mod_cast (Int.natCast_nonneg (n + 1))
  rw [abs_of_nonneg h]
  push_cast
  rfl

private theorem closedBall_ae_eq_ball_complex (c : ℂ) (r : ℝ) :
    (closedBall c r : Set ℂ) =ᵐ[volume] ball c r := by
  have hdiff : (closedBall c r : Set ℂ) \ ball c r ⊆ sphere c r := fun z hz ↦ by
    rw [mem_sphere]
    exact le_antisymm (mem_closedBall.mp hz.1) (not_lt.mp (by simpa [mem_ball] using hz.2))
  have hs : volume (sphere c r) = 0 := Measure.addHaar_sphere volume c r
  refine MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null hdiff hs, ?_⟩
  rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]

private theorem memLp_two_of_continuous_Ioc {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioc 0 (2 * Real.pi))) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) hf.continuousOn
  have : Fact (volume (Ioc (0 : ℝ) (2 * Real.pi)) < ⊤) :=
    ⟨by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine MemLp.mono_exponent (memLp_top_of_bound hf.aestronglyMeasurable C ?_) le_top
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ hC θ (Ioc_subset_Icc_self hθ)

/-- The `n`-th Fourier coefficient of `g ∘ circleMap c ρ` on `[0, 2π]`. -/
private noncomputable def circleFourierCoeff (g : ℂ → ℝ) (c : ℂ) (ρ : ℝ) (n : ℤ) : ℂ :=
  fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (g (circleMap c ρ θ) : ℂ)) n

/-- Holomorphic completion of `planarPoissonIntegral g c ρ` defined by its Fourier power series. -/
private noncomputable def poissonHolSeries (g : ℂ → ℝ) (c : ℂ) (ρ : ℝ) (w : ℂ) : ℂ :=
  circleFourierCoeff g c ρ 0 +
    ∑' n : ℕ, 2 * circleFourierCoeff g c ρ (n + 1 : ℤ) * ((w - c) / ρ) ^ (n + 1)

private theorem circleFourierCoeff_neg {g : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hg : Continuous (fun θ : ℝ ↦ g (circleMap c ρ θ))) (n : ℤ) :
    circleFourierCoeff g c ρ (-n) = starRingEnd ℂ (circleFourierCoeff g c ρ n) := by
  simp only [circleFourierCoeff, fourierCoeffOn_eq_integral, sub_zero, neg_neg,
    Complex.real_smul, map_mul, Complex.conj_ofReal]
  congr 1
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ fourier (-n) (θ : AddCircle (2 * Real.pi)) • (g (circleMap c ρ θ) : ℂ))
      volume 0 (2 * Real.pi) :=
    ((continuous_fourier_coe (-n)).smul (Complex.ofRealCLM.continuous.comp hg)).intervalIntegrable _ _
  have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint
  simp_rw [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul] at hcomm
  rw [show ∫ x in (0 : ℝ)..(2 * Real.pi),
      fourier (T := 2 * Real.pi - 0) n (x : AddCircle (2 * Real.pi - 0)) • (g (circleMap c ρ x) : ℂ) =
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      fourier (T := 2 * Real.pi) n (x : AddCircle (2 * Real.pi)) • (g (circleMap c ρ x) : ℂ) from by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp]
  rw [show ∫ x in (0 : ℝ)..(2 * Real.pi),
      fourier (T := 2 * Real.pi - 0) (-n) (x : AddCircle (2 * Real.pi - 0)) • (g (circleMap c ρ x) : ℂ) =
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) * (g (circleMap c ρ x) : ℂ) from by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp [smul_eq_mul]]
  exact (intervalIntegral.integral_congr fun θ _ ↦ by
    change fourier n (θ : AddCircle (2 * Real.pi)) * (g (circleMap c ρ θ) : ℂ) =
      starRingEnd ℂ (fourier (-n) (θ : AddCircle (2 * Real.pi)) * (g (circleMap c ρ θ) : ℂ))
    rw [map_mul, Complex.conj_ofReal]
    congr 1
    rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_intCast, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast; ring).trans hcomm

/-- Integration by parts for Fourier coefficients of a `C¹` `2π`-periodic complex function. -/
private theorem fourierCoeffOn_deriv_of_periodic {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f (2 * Real.pi)) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos (deriv f) n =
      (I * n) * fourierCoeffOn Real.two_pi_pos f n := by
  simp only [fourierCoeffOn_eq_integral, sub_zero, smul_eq_mul]
  let e : ℝ → ℂ := fun θ ↦ Complex.exp (-I * n * θ)
  have he_eq (θ : ℝ) : fourier (T := 2 * Real.pi - 0) (-n) (θ : AddCircle (2 * Real.pi - 0)) = e θ := by
    rw [fourier_coe_apply, sub_zero]
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  simp_rw [he_eq]
  have he_deriv (θ : ℝ) : HasDerivAt e ((-I * n) * e θ) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (-I * n) * (t : ℂ)) (-I * n) θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (-I * n)
    simpa [e, mul_comm] using h1.cexp
  have hf_deriv (θ : ℝ) : HasDerivAt f (deriv f θ) θ :=
    (hf.differentiable one_ne_zero θ).hasDerivAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := e) (u' := fun θ ↦ (-I * n) * e θ) (v := f) (v' := deriv f)
    (a := 0) (b := 2 * Real.pi)
    (fun θ _ ↦ he_deriv θ) (fun θ _ ↦ hf_deriv θ)
    ((by fun_prop : Continuous fun θ : ℝ ↦ (-I * n) * e θ).intervalIntegrable _ _)
    ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)
  have he_end : e (2 * Real.pi) = 1 := by
    dsimp only [e]
    rw [show -I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (-n : ℤ) * (2 * Real.pi * I) by
      push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-n)
  have he_zero : e 0 = 1 := by simp [e]
  have hf_end : f (2 * Real.pi) = f 0 := by simpa using hper 0
  rw [he_end, he_zero, hf_end, sub_self, zero_sub] at hibp
  rw [hibp, show (fun θ ↦ (-I * (n : ℂ)) * e θ * f θ) = fun θ ↦ (-I * (n : ℂ)) * (e θ * f θ) by
    ext θ; ring, intervalIntegral.integral_const_mul]
  simp only [Complex.real_smul]
  ring

private theorem norm_circleFourierCoeff_le_of_contDiff_three {g : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hg : ContDiff ℝ 3 (fun θ : ℝ ↦ g (circleMap c ρ θ))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℤ, n ≠ 0 →
      ‖circleFourierCoeff g c ρ n‖ ≤ M / |(n : ℝ)| ^ 3 := by
  let f : ℝ → ℂ := fun θ ↦ (g (circleMap c ρ θ) : ℂ)
  have hf : ContDiff ℝ 3 f := Complex.ofRealCLM.contDiff.comp hg
  have hper : Function.Periodic f (2 * Real.pi) := fun θ ↦ by
    simp [f, periodic_circleMap c ρ θ]
  have hper_deriv {h : ℝ → ℂ} (hh : Function.Periodic h (2 * Real.pi)) :
      Function.Periodic (deriv h) (2 * Real.pi) := fun θ ↦ by
    have hcomp := deriv_comp_add_const h (2 * Real.pi) θ
    have heq : (fun t ↦ h (t + 2 * Real.pi)) = h := funext hh
    rw [heq] at hcomp
    exact hcomp.symm
  have hper1 : Function.Periodic (deriv f) (2 * Real.pi) := hper_deriv hper
  have hper2 : Function.Periodic (deriv (deriv f)) (2 * Real.pi) := hper_deriv hper1
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf_d : ContDiff ℝ 2 (deriv f) := (show ContDiff ℝ ((2 : ℕ) + 1) f from hf).deriv'
  have hf2 : ContDiff ℝ 1 (deriv f) := hf_d.of_le (by norm_num)
  have hf3 : ContDiff ℝ 1 (deriv (deriv f)) := (show ContDiff ℝ ((1 : ℕ) + 1) (deriv f) from hf_d).deriv'
  have hc_d3 : Continuous (deriv (deriv (deriv f))) := hf3.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) hc_d3.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun n hn ↦ ?_⟩
  have hstep1 := fourierCoeffOn_deriv_of_periodic hf1 hper n
  have hstep2 := fourierCoeffOn_deriv_of_periodic hf2 hper1 n
  have hstep3 := fourierCoeffOn_deriv_of_periodic hf3 hper2 n
  have heq : fourierCoeffOn Real.two_pi_pos (deriv (deriv (deriv f))) n =
      (I * n) ^ 3 * circleFourierCoeff g c ρ n := by
    change _ = (I * n) ^ 3 * fourierCoeffOn Real.two_pi_pos f n
    rw [hstep3, hstep2, hstep1]
    ring
  have hnorm_in : ‖(I * (n : ℂ)) ^ 3‖ = |(n : ℝ)| ^ 3 := by
    simp [norm_pow, Complex.norm_I, Complex.norm_intCast]
  have hbound : ‖fourierCoeffOn Real.two_pi_pos (deriv (deriv (deriv f))) n‖ ≤ max M 0 := by
    rw [fourierCoeffOn_eq_integral, sub_zero, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := max M 0)
      (f := fun θ : ℝ ↦ fourier (T := 2 * Real.pi) (-n) (θ : AddCircle (2 * Real.pi)) •
        deriv (deriv (deriv f)) θ)
      (a := 0) (b := 2 * Real.pi) fun θ hθ ↦ by
        have hθ' : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
          rw [uIoc_of_le Real.two_pi_pos.le] at hθ
          exact Ioc_subset_Icc_self hθ
        rw [smul_eq_mul, norm_mul, norm_fourier_coe_eq_one, one_mul]
        exact (hM θ hθ').trans (le_max_left _ _)
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hle
    calc 1 / (2 * Real.pi) * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            fourier (T := 2 * Real.pi) (-n) (θ : AddCircle (2 * Real.pi)) •
              deriv (deriv (deriv f)) θ‖
        ≤ 1 / (2 * Real.pi) * (max M 0 * (2 * Real.pi)) := by gcongr
      _ = max M 0 := by field_simp [Real.pi_ne_zero]
  rw [heq, norm_mul, hnorm_in] at hbound
  have hn_pos : 0 < |(n : ℝ)| ^ 3 := by
    have : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    positivity
  exact (le_div_iff₀' hn_pos).mpr hbound

/-- For `g` of class `C³` on `sphere c ρ`, `Re (poissonHolSeries g c ρ w)` agrees with
`planarPoissonIntegral g c ρ w` on `ball c ρ`, and equals `g w` on `sphere c ρ`. -/
private theorem re_poissonHolSeries_eq_planarPoissonIntegral {g : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hg : ContDiff ℝ 3 (fun θ : ℝ ↦ g (circleMap c ρ θ)))
    {w : ℂ} (hw : w ∈ ball c ρ) :
    (poissonHolSeries g c ρ w).re = planarPoissonIntegral g c ρ w := by
  obtain ⟨M, hM0, hM⟩ := norm_circleFourierCoeff_le_of_contDiff_three hg
  have hnorm_w : ‖w - c‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hw
  have hq_lt : ‖(w - c) / ρ‖ < 1 := by
    rw [norm_div, Complex.norm_of_nonneg hρ.le, div_lt_one hρ]
    exact hnorm_w
  have hsum_coeff : Summable (fun n : ℕ ↦ ‖2 * circleFourierCoeff g c ρ (n + 1 : ℤ) * ((w - c) / ρ) ^ (n + 1)‖) := by
    refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).comp_injective Nat.succ_injective
        |>.mul_left (2 * M))
    rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
    have hpow : ‖(w - c) / ρ‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq_lt.le
    have hc := hM (n + 1 : ℤ) (by positivity)
    have hcast : |((n + 1 : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := abs_intCast_add_one n
    rw [hcast] at hc
    calc 2 * ‖circleFourierCoeff g c ρ (n + 1 : ℤ)‖ * ‖(w - c) / ρ‖ ^ (n + 1)
        ≤ 2 * (M / ((n + 1 : ℕ) : ℝ) ^ 3) * 1 := by gcongr
      _ = 2 * M * (1 / ((n.succ : ℕ) : ℝ) ^ 3) := by push_cast; ring
  have hK_re : planarPoissonIntegral g c ρ w =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel c w (circleMap c ρ θ) * g (circleMap c ρ θ) := by
    rw [planarPoissonIntegral_def, Real.circleAverage_def, smul_eq_mul]
    simp [smul_eq_mul]
  have hsum_K : ∀ θ : ℝ,
      HasSum (fun n : ℕ ↦ 2 * (((w - c) / (circleMap c ρ θ - c)) ^ (n + 1)).re)
        (poissonKernel c w (circleMap c ρ θ) - 1) := by
    intro θ
    apply TauCeti.hasSum_poissonKernel
    rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ]
    exact hnorm_w
  have hterm_eq (n : ℕ) :
      (2 * circleFourierCoeff g c ρ (n + 1 : ℤ) * ((w - c) / ρ) ^ (n + 1)).re =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        2 * (((w - c) / (circleMap c ρ θ - c)) ^ (n + 1)).re * g (circleMap c ρ θ) := by
    have h1 : circleFourierCoeff g c ρ (n + 1 : ℤ) * ((w - c) / ρ) ^ (n + 1) =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((w - c) / (circleMap c ρ θ - c)) ^ (n + 1) * (g (circleMap c ρ θ) : ℂ) := by
      simp only [circleFourierCoeff, fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul]
      rw [mul_assoc, ← intervalIntegral.integral_mul_const]
      rw [one_div]
      push_cast
      congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [smul_eq_mul, fourier_coe_apply, sub_zero]
      have hcm : circleMap c ρ θ - c = (ρ : ℂ) * Complex.exp (θ * I) := by
        simp [circleMap]
      have hpow_exp : (Complex.exp (θ * I) ^ (n + 1))⁻¹ =
          Complex.exp (2 * Real.pi * I * ((-(n + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
        congr 1
        push_cast
        field_simp [Real.pi_ne_zero]
      rw [hcm, div_mul_eq_div_div, div_eq_mul_inv (a := (w - c) / (ρ : ℂ)),
        mul_pow, inv_pow, hpow_exp, div_pow]
      ring
    rw [mul_assoc, h1, ← mul_assoc,
      show (2 : ℂ) * (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) = (((2 * Real.pi)⁻¹ * 2 : ℝ) : ℂ) by
        push_cast; ring,
      Complex.re_ofReal_mul]
    have hint_c : IntervalIntegrable (fun θ : ℝ ↦
        ((w - c) / (circleMap c ρ θ - c)) ^ (n + 1) * (g (circleMap c ρ θ) : ℂ)) volume 0 (2 * Real.pi) := by
      refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
      refine Continuous.mul (Continuous.pow (continuous_const.div ?_ ?_) _)
        (Complex.ofRealCLM.continuous.comp hg.continuous)
      · exact (continuous_circleMap c ρ).sub continuous_const
      · intro θ
        rw [show circleMap c ρ θ - c = (ρ : ℂ) * Complex.exp (θ * I) by simp [circleMap]]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _)
    rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((w - c) / (circleMap c ρ θ - c)) ^ (n + 1) * (g (circleMap c ρ θ) : ℂ)).re =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (((w - c) / (circleMap c ρ θ - c)) ^ (n + 1) * (g (circleMap c ρ θ) : ℂ)).re from
        (Complex.reCLM.intervalIntegral_comp_comm hint_c).symm]
    rw [mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp [Complex.mul_re]
    ring
  -- Swap sum and integral using uniform convergence of the geometric series.
  have hcont_g : Continuous (fun θ : ℝ ↦ g (circleMap c ρ θ)) := hg.continuous
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) hcont_g.continuousOn
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0 ⟨le_rfl, Real.two_pi_pos.le⟩)
  have hq_norm : ‖w - c‖ / ρ < 1 := (div_lt_one hρ).mpr hnorm_w
  let f_seq : ℕ → ℝ → ℝ := fun n θ ↦
    2 * (((w - c) / (circleMap c ρ θ - c)) ^ (n + 1)).re * g (circleMap c ρ θ)
  have hsum_int : HasSum (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), f_seq n θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (poissonKernel c w (circleMap c ρ θ) - 1) * g (circleMap c ρ θ)) := by
    simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hcont_f (n : ℕ) : Continuous (f_seq n) :=
      (continuous_const.mul (Complex.continuous_re.comp (Continuous.pow
        (continuous_const.div ((continuous_circleMap c ρ).sub continuous_const) fun θ ↦ by
          change circleMap c ρ θ - c ≠ 0
          rw [show circleMap c ρ θ - c = (ρ : ℂ) * Complex.exp (θ * I) by simp [circleMap]]
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _)) _))).mul hcont_g
    have hpt_bd (n : ℕ) (θ : ℝ) (hθ : θ ∈ Ioc (0 : ℝ) (2 * Real.pi)) :
        ‖f_seq n θ‖ ≤ 2 * (‖w - c‖ / ρ) ^ (n + 1) * Mg := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hre_le : |(((w - c) / (circleMap c ρ θ - c)) ^ (n + 1)).re| ≤ (‖w - c‖ / ρ) ^ (n + 1) := by
        calc |(((w - c) / (circleMap c ρ θ - c)) ^ (n + 1)).re|
            ≤ ‖((w - c) / (circleMap c ρ θ - c)) ^ (n + 1)‖ := Complex.abs_re_le_norm _
          _ = (‖w - c‖ / ‖circleMap c ρ θ - c‖) ^ (n + 1) := by rw [norm_pow, norm_div]
          _ = (‖w - c‖ / ρ) ^ (n + 1) := by
                rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ]
      have hg_le : |g (circleMap c ρ θ)| ≤ Mg := by
        simpa [Real.norm_eq_abs] using hMg θ (Ioc_subset_Icc_self hθ)
      gcongr
    have hbd_summ : Summable (fun n : ℕ ↦ 2 * (‖w - c‖ / ρ) ^ (n + 1) * Mg) :=
      ((summable_geometric_of_lt_one (by positivity) hq_norm).comp_injective
        Nat.succ_injective).mul_left 2 |>.mul_right Mg
    have hnorm_sum : Summable (fun n : ℕ ↦ ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖f_seq n θ‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (hbd_summ.mul_left (2 * Real.pi))
      calc ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖f_seq n θ‖
          ≤ ∫ _ in Ioc (0 : ℝ) (2 * Real.pi), 2 * (‖w - c‖ / ρ) ^ (n + 1) * Mg :=
            setIntegral_mono_on ((hcont_f n).norm.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
              measurableSet_Ioc (hpt_bd n)
        _ = 2 * Real.pi * (2 * (‖w - c‖ / ρ) ^ (n + 1) * Mg) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero]
    have hf_int (n : ℕ) : IntegrableOn (f_seq n) (Ioc 0 (2 * Real.pi)) :=
      (hcont_f n).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have htsum_eq_f : ∀ θ : ℝ, ∑' n : ℕ, f_seq n θ =
        (poissonKernel c w (circleMap c ρ θ) - 1) * g (circleMap c ρ θ) := fun θ ↦
      ((hsum_K θ).mul_right (g (circleMap c ρ θ))).tsum_eq
    have heq_int : ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        (poissonKernel c w (circleMap c ρ θ) - 1) * g (circleMap c ρ θ) =
        ∑' n : ℕ, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), f_seq n θ := by
      simp_rw [← htsum_eq_f]
      exact MeasureTheory.integral_tsum (fun n ↦ (hf_int n).aestronglyMeasurable) (by
        have h1 : (∑' n : ℕ, ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖f_seq n θ‖ₑ) =
            ∑' n : ℕ, ENNReal.ofReal (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖f_seq n θ‖) :=
          tsum_congr fun n ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hf_int n)).symm
        rw [h1, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_sum]
        exact ENNReal.ofReal_ne_top)
    rw [heq_int]
    exact (Summable.of_norm_bounded hnorm_sum (fun n ↦ norm_integral_le_integral_norm _)).hasSum
  have hzero_term : (circleFourierCoeff g c ρ 0).re =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap c ρ θ) := by
    simp only [circleFourierCoeff, fourierCoeffOn_eq_integral, sub_zero, neg_zero, fourier_zero,
      one_smul, Complex.real_smul, Complex.re_ofReal_mul]
    rw [one_div]
    congr 1
    have h1 := Complex.ofRealCLM.intervalIntegral_comp_comm
      (hcont_g.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    have h2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), (g (circleMap c ρ θ) : ℂ)) =
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap c ρ θ) : ℝ) : ℂ) := h1
    rw [h2, Complex.ofReal_re]
  have hsum_re : (poissonHolSeries g c ρ w).re =
      (circleFourierCoeff g c ρ 0).re +
        ∑' n : ℕ, (2 * circleFourierCoeff g c ρ (n + 1 : ℤ) * ((w - c) / ρ) ^ (n + 1)).re := by
    rw [poissonHolSeries, Complex.add_re]
    congr 1
    exact (Complex.reCLM.hasSum hsum_coeff.of_norm.hasSum).tsum_eq.symm
  rw [hsum_re, hzero_term]
  simp_rw [hterm_eq]
  rw [tsum_mul_left, hsum_int.tsum_eq, hK_re, ← mul_add, ← intervalIntegral.integral_add]
  · congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ by ring
  · exact hcont_g.intervalIntegrable _ _
  · refine (Continuous.mul ?_ hcont_g).intervalIntegrable _ _
    have hnw : w ∉ sphere c |ρ| := by
      rw [mem_sphere_iff_norm, abs_of_pos hρ]; exact hnorm_w.ne
    exact ((continuousOn_poissonKernel hnw).comp_continuous (continuous_circleMap c ρ)
      fun θ ↦ by simp [mem_sphere_iff_norm, abs_of_pos hρ]).sub continuous_const

/-- The holomorphic derivative series of `poissonHolSeries g c ρ`. -/
private noncomputable def poissonHolDerivSeries (g : ℂ → ℝ) (c : ℂ) (ρ : ℝ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℂ) / ρ) * circleFourierCoeff g c ρ (n + 1 : ℤ) *
    ((w - c) / ρ) ^ n

/-- Uniform derivative bound on `poissonHolSeries` from `C³` regularity on the circle. -/
private theorem norm_poissonHolDerivSeries_le {g : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hg : ContDiff ℝ 3 (fun θ : ℝ ↦ g (circleMap c ρ θ))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w ∈ closedBall c ρ, ‖poissonHolDerivSeries g c ρ w‖ ≤ B := by
  obtain ⟨M, hM0, hM⟩ := norm_circleFourierCoeff_le_of_contDiff_three hg
  have hsumm : Summable (fun n : ℕ ↦ (2 * M / ρ) * (1 / ((n.succ : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).mul_left _
  refine ⟨∑' n : ℕ, (2 * M / ρ) * (1 / ((n.succ : ℕ) : ℝ) ^ 2),
    tsum_nonneg fun n ↦ by positivity, fun w hw ↦ ?_⟩
  have hq : ‖(w - c) / ρ‖ ≤ 1 := by
    rw [norm_div, Complex.norm_of_nonneg hρ.le, div_le_one hρ]
    simpa [mem_closedBall, dist_eq_norm] using hw
  have hbound (n : ℕ) :
      ‖(2 * ((n + 1 : ℕ) : ℂ) / ρ) * circleFourierCoeff g c ρ (n + 1 : ℤ) *
        ((w - c) / ρ) ^ n‖ ≤ (2 * M / ρ) * (1 / ((n.succ : ℕ) : ℝ) ^ 2) := by
    rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_natCast,
      Complex.norm_of_nonneg hρ.le, norm_pow]
    have hc := hM (n + 1 : ℤ) (by positivity)
    have hcast : |((n + 1 : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := abs_intCast_add_one n
    rw [hcast] at hc
    have hpow : ‖(w - c) / ρ‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hq
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    calc 2 * ((n + 1 : ℕ) : ℝ) / ρ * ‖circleFourierCoeff g c ρ (n + 1 : ℤ)‖ *
          ‖(w - c) / ρ‖ ^ n
        ≤ 2 * ((n + 1 : ℕ) : ℝ) / ρ * (M / ((n + 1 : ℕ) : ℝ) ^ 3) * 1 := by gcongr
      _ = (2 * M / ρ) * (1 / ((n.succ : ℕ) : ℝ) ^ 2) := by
          push_cast; field_simp [hρ.ne', hpos.ne']
  exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hsumm)).trans
    (Summable.tsum_le_tsum hbound (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hsumm) hsumm)

/-- `poissonHolSeries g c ρ` is holomorphic on `ball c ρ` with complex derivative
`poissonHolDerivSeries g c ρ`. -/
private theorem hasDerivAt_poissonHolSeries {g : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hg : ContDiff ℝ 3 (fun θ : ℝ ↦ g (circleMap c ρ θ)))
    {w : ℂ} (hw : w ∈ ball c ρ) :
    HasDerivAt (poissonHolSeries g c ρ) (poissonHolDerivSeries g c ρ w) w := by
  obtain ⟨M, hM0, hM⟩ := norm_circleFourierCoeff_le_of_contDiff_three hg
  have hnorm_w : ‖w - c‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hw
  let f : ℕ → ℂ → ℂ := fun n z ↦ 2 * circleFourierCoeff g c ρ (n + 1 : ℤ) * ((z - c) / ρ) ^ (n + 1)
  let f' : ℕ → ℂ → ℂ := fun n z ↦
    (2 * ((n + 1 : ℕ) : ℂ) / ρ) * circleFourierCoeff g c ρ (n + 1 : ℤ) * ((z - c) / ρ) ^ n
  have hderiv_term (n : ℕ) (z : ℂ) : HasDerivAt (f n) (f' n z) z := by
    have hq : HasDerivAt (fun ζ : ℂ ↦ (ζ - c) / (ρ : ℂ)) (ρ : ℂ)⁻¹ z := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id z).sub_const c).div_const (ρ : ℂ)
    have hpow := hq.pow (n + 1)
    convert hpow.const_mul (2 * circleFourierCoeff g c ρ (n + 1 : ℤ)) using 1
    simp only [f', Nat.add_sub_cancel]
    ring
  have hbound : ∀ n : ℕ, ∀ z ∈ ball c ρ,
      ‖f' n z‖ ≤ (2 * M / ρ) * (1 / ((n.succ : ℕ) : ℝ) ^ 2) := by
    intro n z hz
    have hqz : ‖(z - c) / ρ‖ ≤ 1 := by
      rw [norm_div, Complex.norm_of_nonneg hρ.le, div_le_one hρ]
      exact (by simpa [mem_ball, dist_eq_norm] using hz : ‖z - c‖ < ρ).le
    rw [show f' n z = (2 * ((n + 1 : ℕ) : ℂ) / ρ) * circleFourierCoeff g c ρ (n + 1 : ℤ) *
        ((z - c) / ρ) ^ n from rfl, norm_mul, norm_mul, norm_div, norm_mul,
      Complex.norm_ofNat, Complex.norm_natCast, Complex.norm_of_nonneg hρ.le, norm_pow]
    have hc := hM (n + 1 : ℤ) (by positivity)
    have hcast : |((n + 1 : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := abs_intCast_add_one n
    rw [hcast] at hc
    have hpow : ‖(z - c) / ρ‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hqz
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    calc 2 * ((n + 1 : ℕ) : ℝ) / ρ * ‖circleFourierCoeff g c ρ (n + 1 : ℤ)‖ *
          ‖(z - c) / ρ‖ ^ n
        ≤ 2 * ((n + 1 : ℕ) : ℝ) / ρ * (M / ((n + 1 : ℕ) : ℝ) ^ 3) * 1 := by gcongr
      _ = (2 * M / ρ) * (1 / ((n.succ : ℕ) : ℝ) ^ 2) := by
          push_cast; field_simp [hρ.ne', hpos.ne']
  have hsumm_u : Summable (fun n : ℕ ↦ (2 * M / ρ) * (1 / ((n.succ : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).mul_left _
  have hsumm_f : Summable (fun n : ℕ ↦ f n c) := by
    refine summable_of_ne_finset_zero (s := ∅) fun n _ ↦ ?_
    simp [f]
  have htsum_d := hasDerivAt_tsum_of_isPreconnected hsumm_u isOpen_ball (convex_ball c ρ).isPreconnected
    (fun n z _ ↦ hderiv_term n z) hbound (mem_ball_self hρ) hsumm_f hw
  exact htsum_d.const_add (circleFourierCoeff g c ρ 0)

/-- The holomorphic completion `poissonHolSeries g c ρ` is continuous on `closedBall c ρ`, and its
real part agrees with `g` on `sphere c ρ`. -/
private theorem continuousOn_poissonHolSeries_and_re_eq {g : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hg : ContDiff ℝ 3 (fun θ : ℝ ↦ g (circleMap c ρ θ))) :
    ContinuousOn (poissonHolSeries g c ρ) (closedBall c ρ) ∧
    ∀ z ∈ sphere c ρ, (poissonHolSeries g c ρ z).re = g z := by
  obtain ⟨M, hM0, hM⟩ := norm_circleFourierCoeff_le_of_contDiff_three hg
  have hsumm_u : Summable (fun n : ℕ ↦ 2 * M * (1 / ((n.succ : ℕ) : ℝ) ^ 3)) :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).comp_injective
      Nat.succ_injective).mul_left _
  have hbound (n : ℕ) (w : ℂ) (hw : w ∈ closedBall c ρ) :
      ‖2 * circleFourierCoeff g c ρ (n + 1 : ℤ) * ((w - c) / ρ) ^ (n + 1)‖ ≤
        2 * M * (1 / ((n.succ : ℕ) : ℝ) ^ 3) := by
    have hq : ‖(w - c) / ρ‖ ≤ 1 := by
      rw [norm_div, Complex.norm_of_nonneg hρ.le, div_le_one hρ]
      simpa [mem_closedBall, dist_eq_norm] using hw
    rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
    have hc := hM (n + 1 : ℤ) (by positivity)
    have hcast : |((n + 1 : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := abs_intCast_add_one n
    rw [hcast] at hc
    have hpow : ‖(w - c) / ρ‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq
    calc 2 * ‖circleFourierCoeff g c ρ (n + 1 : ℤ)‖ * ‖(w - c) / ρ‖ ^ (n + 1)
        ≤ 2 * (M / ((n + 1 : ℕ) : ℝ) ^ 3) * 1 := by gcongr
      _ = 2 * M * (1 / ((n.succ : ℕ) : ℝ) ^ 3) := by push_cast; ring
  have hcont : ContinuousOn (poissonHolSeries g c ρ) (closedBall c ρ) := by
    refine continuousOn_const.add ?_
    exact continuousOn_tsum (fun n ↦ by fun_prop) hsumm_u hbound
  refine ⟨hcont, fun z hz ↦ ?_⟩
  have hmem : z ∈ sphere c |ρ| := by rwa [abs_of_pos hρ]
  have ⟨θ, hθ_eq⟩ : ∃ θ : ℝ, circleMap c ρ θ = z := by
    have hnorm : ‖z - c‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hz
    refine ⟨Complex.arg (z - c), ?_⟩
    rw [circleMap, ← hnorm, Complex.norm_mul_exp_arg_mul_I]
    ring
  subst hθ_eq
  have hsumm_z : Summable (fun n : ℤ ↦ ‖circleFourierCoeff g c ρ n‖) := by
    have hpos : Summable (fun n : ℕ ↦ ‖circleFourierCoeff g c ρ (n + 1 : ℤ)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).comp_injective
          Nat.succ_injective).mul_left M)
      have hc := hM (n + 1 : ℤ) (by positivity)
      have hcast : |((n + 1 : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := abs_intCast_add_one n
      rw [hcast] at hc
      simpa [div_eq_mul_inv] using hc
    have hneg : Summable (fun n : ℕ ↦ ‖circleFourierCoeff g c ρ (-(n + 1 : ℤ))‖) := by
      refine hpos.congr fun n ↦ ?_
      rw [circleFourierCoeff_neg hg.continuous, RCLike.norm_conj]
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨(summable_nat_add_iff 1).mp (by simpa using hpos),
      (summable_nat_add_iff 1).mp (by simpa [neg_add] using hneg)⟩
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hper : Function.Periodic (fun t : ℝ ↦ (g (circleMap c ρ t) : ℂ)) (2 * Real.pi) :=
    fun t ↦ by simp [periodic_circleMap c ρ t]
  have hlift_cont : Continuous hper.lift :=
    continuous_quot_lift _ (Complex.ofRealCLM.continuous.comp hg.continuous)
  have hfc_eq : ∀ n : ℤ, fourierCoeff hper.lift n = circleFourierCoeff g c ρ n := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral _ n 0, circleFourierCoeff, fourierCoeffOn_eq_integral]
    simp only [zero_add, sub_zero, one_div, smul_eq_mul, Complex.real_smul]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    change fourier (-n) (x : AddCircle (2 * Real.pi)) * (g (circleMap c ρ x) : ℂ) =
      fourier (T := 2 * Real.pi - 0) (-n) (x : AddCircle (2 * Real.pi - 0)) * (g (circleMap c ρ x) : ℂ)
    rw [fourier_coe_apply, fourier_coe_apply, sub_zero]
  have hsum_eq := hasSum_fourier_series_of_summable
    (f := ContinuousMap.mk hper.lift hlift_cont)
    (hsumm_z.of_norm.congr fun n ↦ (hfc_eq n).symm)
  have hsumm_cm : Summable (fun n : ℤ ↦ circleFourierCoeff g c ρ n •
      (fourier (T := 2 * Real.pi) n : C(AddCircle (2 * Real.pi), ℂ))) := by
    refine Summable.of_norm_bounded hsumm_z fun n ↦ ?_
    rw [norm_smul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (norm_fourier_coe_eq_one n t).le
  have hpt : (∑' n : ℤ, circleFourierCoeff g c ρ n * fourier n (θ : AddCircle (2 * Real.pi))) =
      (g (circleMap c ρ θ) : ℂ) := by
    have h1 := congrFun (congrArg DFunLike.coe hsum_eq.tsum_eq) (θ : AddCircle (2 * Real.pi))
    have h2 : (∑' n : ℤ, circleFourierCoeff g c ρ n •
        (fourier (T := 2 * Real.pi) n : C(AddCircle (2 * Real.pi), ℂ))) (θ : AddCircle (2 * Real.pi)) =
        ∑' n : ℤ, circleFourierCoeff g c ρ n * fourier n (θ : AddCircle (2 * Real.pi)) := by
      simpa using (ContinuousMap.evalCLM ℝ (θ : AddCircle (2 * Real.pi))).map_tsum hsumm_cm
    rw [← h2]
    simpa [hfc_eq] using h1
  have hre_pt : (∑' n : ℤ, circleFourierCoeff g c ρ n * fourier n (θ : AddCircle (2 * Real.pi))).re =
      g (circleMap c ρ θ) := by
    rw [hpt, Complex.ofReal_re]
  rw [← hre_pt]
  have hcm : (circleMap c ρ θ - c) / (ρ : ℂ) = Complex.exp (θ * I) := by
    rw [circleMap_sub_center, circleMap, zero_add]
    field_simp [Complex.ofReal_ne_zero.mpr hρ.ne']
  have hsumm_c : Summable (fun n : ℤ ↦ circleFourierCoeff g c ρ n *
      fourier n (θ : AddCircle (2 * Real.pi))) := by
    refine hsumm_z.of_norm_bounded fun n ↦ ?_
    rw [norm_mul, norm_fourier_coe_eq_one, mul_one]
  rw [show (∑' n : ℤ, circleFourierCoeff g c ρ n * fourier n (θ : AddCircle (2 * Real.pi))).re =
      Complex.reCLM (∑' n : ℤ, circleFourierCoeff g c ρ n * fourier n (θ : AddCircle (2 * Real.pi))) from rfl,
    Complex.reCLM.map_tsum hsumm_c]
  rw [poissonHolSeries, Complex.add_re]
  rw [show (∑' n : ℕ, 2 * circleFourierCoeff g c ρ (n + 1 : ℤ) * ((circleMap c ρ θ - c) / ρ) ^ (n + 1)).re =
      Complex.reCLM (∑' n : ℕ, 2 * circleFourierCoeff g c ρ (n + 1 : ℤ) * ((circleMap c ρ θ - c) / ρ) ^ (n + 1)) from rfl]
  rw [Complex.reCLM.map_tsum (Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ hbound n (circleMap c ρ θ) (sphere_subset_closedBall hz)) hsumm_u))]
  have hsumm_re : Summable (fun n : ℤ ↦
      (circleFourierCoeff g c ρ n * fourier n (θ : AddCircle (2 * Real.pi))).re) :=
    hsumm_c.norm.of_norm_bounded fun n ↦ Complex.abs_re_le_norm _
  simp only [Complex.reCLM_apply]
  rw [tsum_int_eq_zero_add_tsum_pnat hsumm_re]
  have hf_zero : (circleFourierCoeff g c ρ 0 * fourier 0 (θ : AddCircle (2 * Real.pi))).re =
      (circleFourierCoeff g c ρ 0).re := by simp
  have hpos_s : Summable (fun n : ℕ+ ↦
      (circleFourierCoeff g c ρ (n : ℤ) * fourier (n : ℤ) (θ : AddCircle (2 * Real.pi))).re) :=
    hsumm_re.comp_injective fun _ _ h ↦ PNat.eq (by exact_mod_cast h)
  have hneg_s : Summable (fun n : ℕ+ ↦
      (circleFourierCoeff g c ρ (-(n : ℤ)) * fourier (-(n : ℤ)) (θ : AddCircle (2 * Real.pi))).re) :=
    hsumm_re.comp_injective fun _ _ h ↦ PNat.eq (by exact_mod_cast neg_injective h)
  have hsym_pt (n : ℕ+) :
      (circleFourierCoeff g c ρ (-(n : ℤ)) * fourier (-(n : ℤ)) (θ : AddCircle (2 * Real.pi))).re =
      (circleFourierCoeff g c ρ (n : ℤ) * fourier (n : ℤ) (θ : AddCircle (2 * Real.pi))).re := by
    have hfn : fourier (-(n : ℤ)) (θ : AddCircle (2 * Real.pi)) =
        starRingEnd ℂ (fourier (n : ℤ) (θ : AddCircle (2 * Real.pi))) := by
      rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_conj]
      congr 1; simp [Complex.conj_I, map_ofNat]
    rw [hfn, circleFourierCoeff_neg hg.continuous, ← map_mul, Complex.conj_re]
  simp only [hf_zero, add_assoc]
  congr 1
  rw [show (∑' n : ℕ+, (circleFourierCoeff g c ρ (n : ℤ) *
        fourier (n : ℤ) (θ : AddCircle (2 * Real.pi))).re) +
      (∑' n : ℕ+, (circleFourierCoeff g c ρ (-(n : ℤ)) *
        fourier (-(n : ℤ)) (θ : AddCircle (2 * Real.pi))).re) =
      ∑' n : ℕ+, 2 * (circleFourierCoeff g c ρ (n : ℤ) *
        fourier (n : ℤ) (θ : AddCircle (2 * Real.pi))).re by
    rw [tsum_congr hsym_pt, ← hpos_s.tsum_add hpos_s]
    refine tsum_congr fun n ↦ by ring]
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦
    2 * (circleFourierCoeff g c ρ (n : ℤ) *
      fourier (T := 2 * Real.pi) (n : ℤ) (θ : AddCircle (2 * Real.pi))).re)]
  refine tsum_congr fun n ↦ ?_
  have hfp : fourier (T := 2 * Real.pi) ((n + 1 : ℕ) : ℤ) (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (θ * I) ^ (n + 1) := by
    rw [fourier_coe_apply, ← Complex.exp_nat_mul]
    congr 1; field_simp [Real.pi_ne_zero]; push_cast; ring
  rw [hcm, hfp, show (2 : ℝ) * (circleFourierCoeff g c ρ ((n + 1 : ℕ) : ℤ) *
      Complex.exp (θ * I) ^ (n + 1)).re =
      ((2 : ℂ) * (circleFourierCoeff g c ρ ((n + 1 : ℕ) : ℤ) *
        Complex.exp (θ * I) ^ (n + 1))).re by simp [Complex.mul_re]]
  congr 1; push_cast; ring

private theorem poissonHolDerivSeries_circle_parseval {g : ℂ → ℝ} {c : ℂ} {ρ r : ℝ}
    (hρ : 0 < ρ) (hg : ContDiff ℝ 3 (fun θ : ℝ ↦ g (circleMap c ρ θ)))
    (hr : r ∈ Ioc 0 ρ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖poissonHolDerivSeries g c ρ (circleMap c r θ)‖ ^ 2 =
      ∑' n : ℕ, (8 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / ρ ^ 2) *
        ‖circleFourierCoeff g c ρ (n + 1 : ℤ)‖ ^ 2 * (r / ρ) ^ (2 * n) := by
  let Hder := poissonHolDerivSeries g c ρ
  let a : ℤ → ℂ := circleFourierCoeff g c ρ
  obtain ⟨M, hM0, hM⟩ := norm_circleFourierCoeff_le_of_contDiff_three hg
  let coeff : ℕ → ℂ := fun n ↦
    (2 * ((n + 1 : ℕ) : ℂ) / ρ) * a (n + 1 : ℤ) * ((r / ρ : ℝ) : ℂ) ^ n
  have hcoeff_sum : Summable (fun n : ℕ ↦ ‖coeff n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).mul_left
        (2 * M / ρ))
    dsimp only [coeff]
    rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_natCast,
      Complex.norm_of_nonneg hρ.le, norm_pow, Complex.norm_of_nonneg (div_nonneg hr.1.le hρ.le)]
    have hc := hM (n + 1 : ℤ) (by positivity)
    have hcast : |((n + 1 : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := abs_intCast_add_one n
    rw [hcast] at hc
    have hpow : (r / ρ) ^ n ≤ 1 := pow_le_one₀ (div_nonneg hr.1.le hρ.le) ((div_le_one hρ).mpr hr.2)
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    calc 2 * ((n + 1 : ℕ) : ℝ) / ρ * ‖a (n + 1 : ℤ)‖ * (r / ρ) ^ n
        ≤ 2 * ((n + 1 : ℕ) : ℝ) / ρ * (M / ((n + 1 : ℕ) : ℝ) ^ 3) * 1 := by
          gcongr
          exact pow_nonneg (div_nonneg hr.1.le hρ.le) n
      _ = 2 * M / ρ * (1 / ((n.succ : ℕ) : ℝ) ^ 2) := by
          push_cast; field_simp [hρ.ne', hpos.ne']
  have hseries (θ : ℝ) : Hder (circleMap c r θ) =
      ∑' n : ℕ, coeff n * fourier (n : ℤ) (θ : AddCircle (2 * Real.pi)) := by
    dsimp only [Hder, poissonHolDerivSeries]
    refine tsum_congr fun n ↦ ?_
    have hcm : (circleMap c r θ - c) / (ρ : ℂ) = ((r / ρ : ℝ) : ℂ) * Complex.exp (θ * I) := by
      rw [circleMap_sub_center, circleMap, zero_add]; push_cast; ring
    rw [hcm, mul_pow, fourier_coe_apply, ← Complex.exp_nat_mul]
    have hexp : Complex.exp ((n : ℂ) * (θ * I)) =
        Complex.exp (2 * Real.pi * I * (n : ℂ) * (θ : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) := by
      congr 1; field_simp [Real.pi_ne_zero]; push_cast; ring
    rw [hexp]; dsimp only [coeff]
    push_cast; ring
  have hcont_H : Continuous (fun θ : ℝ ↦ Hder (circleMap c r θ)) := by
    have hsum_f (n : ℕ) : ∀ θ : ℝ,
        ‖coeff n * fourier (n : ℤ) (θ : AddCircle (2 * Real.pi))‖ ≤ ‖coeff n‖ := fun θ ↦ by
      rw [norm_mul, norm_fourier_coe_eq_one, mul_one]
    have : Continuous (fun θ : ℝ ↦ ∑' n : ℕ, coeff n * fourier (n : ℤ) (θ : AddCircle (2 * Real.pi))) :=
      continuous_tsum (fun n ↦ continuous_const.mul (continuous_fourier_coe (n : ℤ))) hcoeff_sum hsum_f
    exact this.congr fun θ ↦ (hseries θ).symm
  have hL2 : MemLp (fun θ : ℝ ↦ Hder (circleMap c r θ)) 2
      (volume.restrict (Ioc 0 (2 * Real.pi))) := memLp_two_of_continuous_Ioc hcont_H
  have hfc_H (k : ℤ) : fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ Hder (circleMap c r θ)) k =
      if 0 ≤ k then coeff k.toNat else 0 := by
    rw [fourierCoeffOn_eq_integral, sub_zero, one_div]
    simp_rw [hseries, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul]
    have hterm_int (n : ℕ) : IntegrableOn
        (fun θ : ℝ ↦ fourier (-k) (θ : AddCircle (2 * Real.pi)) *
          (coeff n * fourier (n : ℤ) (θ : AddCircle (2 * Real.pi))))
        (Ioc 0 (2 * Real.pi)) :=
      ((continuous_fourier_coe (-k)).mul (continuous_const.mul (continuous_fourier_coe (n : ℤ)))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hnorm_sum : Summable (fun n : ℕ ↦ ∫ θ in Ioc 0 (2 * Real.pi),
        ‖fourier (-k) (θ : AddCircle (2 * Real.pi)) *
          (coeff n * fourier (n : ℤ) (θ : AddCircle (2 * Real.pi)))‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (hcoeff_sum.mul_left (2 * Real.pi))
      have heq_n : ∫ θ in Ioc 0 (2 * Real.pi),
          ‖fourier (-k) (θ : AddCircle (2 * Real.pi)) *
            (coeff n * fourier (n : ℤ) (θ : AddCircle (2 * Real.pi)))‖ =
          2 * Real.pi * ‖coeff n‖ := by
        calc ∫ θ in Ioc 0 (2 * Real.pi),
              ‖fourier (-k) (θ : AddCircle (2 * Real.pi)) *
                (coeff n * fourier (n : ℤ) (θ : AddCircle (2 * Real.pi)))‖
            = ∫ θ in Ioc 0 (2 * Real.pi), ‖coeff n‖ := by
                refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
                rw [norm_mul, norm_mul, norm_fourier_coe_eq_one, norm_fourier_coe_eq_one, one_mul, mul_one]
          _ = 2 * Real.pi * ‖coeff n‖ := by
                rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero]
      exact heq_n.le
    have hswap : (∫ θ in Ioc 0 (2 * Real.pi), fourier (-k) (θ : AddCircle (2 * Real.pi)) *
          ∑' n : ℕ, coeff n * fourier (n : ℤ) (θ : AddCircle (2 * Real.pi))) =
          ∑' n : ℕ, ∫ θ in Ioc 0 (2 * Real.pi), fourier (-k) (θ : AddCircle (2 * Real.pi)) *
            (coeff n * fourier (n : ℤ) (θ : AddCircle (2 * Real.pi))) := by
      simp_rw [← tsum_mul_left]
      exact MeasureTheory.integral_tsum (fun n ↦ (hterm_int n).aestronglyMeasurable)
        (by
          have : (∑' n : ℕ, ∫⁻ θ in Ioc 0 (2 * Real.pi),
              ‖fourier (-k) (θ : AddCircle (2 * Real.pi)) *
                (coeff n * fourier (n : ℤ) (θ : AddCircle (2 * Real.pi)))‖ₑ) =
              ∑' n : ℕ, ENNReal.ofReal (∫ θ in Ioc 0 (2 * Real.pi),
              ‖fourier (-k) (θ : AddCircle (2 * Real.pi)) *
                (coeff n * fourier (n : ℤ) (θ : AddCircle (2 * Real.pi)))‖) :=
            tsum_congr fun n ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hterm_int n)).symm
          rw [this, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_sum]
          exact ENNReal.ofReal_ne_top)
    rw [hswap]
    have hterm_summ : Summable (fun n : ℕ ↦ ∫ θ in Ioc 0 (2 * Real.pi),
        fourier (-k) (θ : AddCircle (2 * Real.pi)) *
          (coeff n * fourier (n : ℤ) (θ : AddCircle (2 * Real.pi)))) :=
      Summable.of_norm_bounded hnorm_sum fun n ↦ norm_integral_le_integral_norm _
    have horth (n : ℕ) : (2 * Real.pi)⁻¹ • ∫ θ in Ioc 0 (2 * Real.pi),
        fourier (-k) (θ : AddCircle (2 * Real.pi)) *
          (coeff n * fourier (n : ℤ) (θ : AddCircle (2 * Real.pi))) =
        if (n : ℤ) = k then coeff n else 0 := by
      rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
      have heq : (fun θ : ℝ ↦ fourier (-k) (θ : AddCircle (2 * Real.pi)) *
          (coeff n * fourier (n : ℤ) (θ : AddCircle (2 * Real.pi)))) =
          fun θ : ℝ ↦ coeff n * fourier ((n : ℤ) - k) (θ : AddCircle (2 * Real.pi)) := by
        ext θ; rw [sub_eq_add_neg, fourier_add]; ring
      rw [heq, intervalIntegral.integral_const_mul]
      by_cases hnk : (n : ℤ) = k
      · rw [ite_eq_left hnk, hnk, sub_self,
          show (fun x : ℝ ↦ fourier 0 (x : AddCircle (2 * Real.pi))) = fun _ ↦ (1 : ℂ) by
            ext x; simp]
        simp only [intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
        push_cast; field_simp [Real.pi_ne_zero]
      · rw [ite_eq_right hnk]
        have hm : (n : ℤ) - k ≠ 0 := sub_ne_zero.mpr hnk
        have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi),
            fourier ((n : ℤ) - k) (θ : AddCircle (2 * Real.pi)) = 0 := by
          have heq_e : (fun θ : ℝ ↦ fourier ((n : ℤ) - k) (θ : AddCircle (2 * Real.pi))) =
              fun θ : ℝ ↦ Complex.exp (I * (((n : ℤ) - k : ℤ) : ℂ) * θ) := by
            ext θ; rw [fourier_coe_apply]; congr 1; push_cast; field_simp [Real.pi_ne_zero]
          rw [heq_e]
          have hIm : I * (((n : ℤ) - k : ℤ) : ℂ) ≠ 0 :=
            mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun θ : ℝ ↦ Complex.exp (I * (((n : ℤ) - k : ℤ) : ℂ) * θ) /
              (I * (((n : ℤ) - k : ℤ) : ℂ)))
            (f' := fun θ : ℝ ↦ Complex.exp (I * (((n : ℤ) - k : ℤ) : ℂ) * θ))
            (a := 0) (b := 2 * Real.pi)
            (fun θ _ ↦ by
              have h1 : HasDerivAt (fun t : ℝ ↦ I * (((n : ℤ) - k : ℤ) : ℂ) * (t : ℂ))
                  (I * (((n : ℤ) - k : ℤ) : ℂ)) θ := by
                simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul
                  (I * (((n : ℤ) - k : ℤ) : ℂ))
              have h2 := h1.cexp.div_const (I * (((n : ℤ) - k : ℤ) : ℂ))
              rw [show Complex.exp (I * (((n : ℤ) - k : ℤ) : ℂ) * ↑θ) *
                  (I * (((n : ℤ) - k : ℤ) : ℂ)) / (I * (((n : ℤ) - k : ℤ) : ℂ)) =
                Complex.exp (I * (((n : ℤ) - k : ℤ) : ℂ) * ↑θ) from
                mul_div_cancel_right₀ _ hIm] at h2
              exact h2)
            ((by fun_prop : Continuous _).intervalIntegrable _ _)
          have h2pi : Complex.exp (I * (((n : ℤ) - k : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
            rw [show I * (((n : ℤ) - k : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
              (((n : ℤ) - k : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring]
            exact Complex.exp_int_mul_two_pi_mul_I ((n : ℤ) - k)
          rw [hftc, h2pi]
          simp
        rw [hzero, mul_zero, smul_zero]
    rw [Complex.real_smul, ← tsum_mul_left]
    simp_rw [← Complex.real_smul, horth]
    split_ifs with hk
    · rw [tsum_eq_single k.toNat]
      · rw [ite_eq_left (Int.toNat_of_nonneg hk)]
      · intro n hn
        rw [ite_eq_right fun h ↦ hn (by omega)]
    · have hz : ∀ n : ℕ, (if (n : ℤ) = k then coeff n else 0) = 0 := fun n ↦
        ite_eq_right (by omega : (n : ℤ) ≠ k)
      rw [tsum_congr hz, tsum_zero]
  have hparse := hasSum_sq_fourierCoeffOn Real.two_pi_pos hL2
  rw [sub_zero] at hparse
  have htsum_eq := hparse.tsum_eq
  rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Hder (circleMap c r θ)‖ ^ 2) =
      2 * Real.pi * ∑' k : ℤ, ‖fourierCoeffOn Real.two_pi_pos
        (fun θ : ℝ ↦ Hder (circleMap c r θ)) k‖ ^ 2 by
    rw [htsum_eq, smul_eq_mul]
    field_simp [Real.pi_ne_zero]]
  simp_rw [hfc_H]
  have hsum_k : Summable (fun k : ℤ ↦ ‖if 0 ≤ k then coeff k.toNat else 0‖ ^ 2) := by
    simpa [hfc_H] using hparse.summable
  rw [tsum_int_eq_zero_add_tsum_pnat hsum_k]
  have hneg_zero : ∑' n : ℕ+, ‖if (0 : ℤ) ≤ -(n : ℤ) then coeff (-(n : ℤ)).toNat else 0‖ ^ 2 = 0 := by
    have : ∀ n : ℕ+, ‖if (0 : ℤ) ≤ -(n : ℤ) then coeff (-(n : ℤ)).toNat else 0‖ ^ 2 = 0 := fun n ↦ by
      rw [ite_eq_right (by have := n.pos; omega : ¬ (0 : ℤ) ≤ -(n : ℤ))]; simp
    simp_rw [this]; exact tsum_zero
  rw [hneg_zero, add_zero, ite_eq_left (le_refl (0 : ℤ)), show (0 : ℤ).toNat = 0 from rfl]
  have hsq_summ : Summable (fun n : ℕ ↦ ‖coeff n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun n ↦ by
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          (hcoeff_sum.le_tsum n fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
      (hcoeff_sum.mul_left _)
  have hsum_nat : (‖coeff 0‖ ^ 2 + ∑' n : ℕ+, ‖if (0 : ℤ) ≤ (n : ℤ) then coeff (n : ℤ).toNat else 0‖ ^ 2) =
      ∑' n : ℕ, ‖coeff n‖ ^ 2 := by
    rw [hsq_summ.tsum_eq_zero_add]
    congr 1
    have hpos_eq : (fun n : ℕ+ ↦ ‖if (0 : ℤ) ≤ (n : ℤ) then coeff (n : ℤ).toNat else 0‖ ^ 2) =
        fun n : ℕ+ ↦ ‖coeff (n : ℕ)‖ ^ 2 := by
      ext n; rw [ite_eq_left (by positivity : (0 : ℤ) ≤ (n : ℤ))]; simp
    rw [hpos_eq]
    exact tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ ‖coeff n‖ ^ 2)
  rw [hsum_nat, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  dsimp only [coeff]
  rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_natCast,
    Complex.norm_of_nonneg hρ.le, norm_pow, Complex.norm_of_nonneg (div_nonneg hr.1.le hρ.le)]
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm n 2]
  ring

private theorem integral_ball_eq_polar_Ioc {f : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hcont : ContinuousOn f (closedBall c ρ)) :
    ∫ z in ball c ρ, f z =
      ∫ r in Ioc 0 ρ, r * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap c r θ) := by
  have hcb : ∫ z in ball c ρ, f z =
      ∫ z in {z : ℂ | 0 ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ ρ}, f z := by
    refine setIntegral_congr_set ?_
    have heq : {z : ℂ | 0 ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ ρ} = closedBall c ρ := by
      ext z; simp [mem_closedBall, dist_eq_norm]
    rw [heq]
    exact (closedBall_ae_eq_ball_complex c ρ).symm
  rw [hcb, ← Complex.integral_comp_polarCoord_symm_Icc (b := ρ) f c le_rfl,
    Icc_prod_eq, Measure.volume_eq_prod]
  have hint_p : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • f (c + Complex.polarCoord.symm p))
      (Icc 0 ρ ×ˢ Icc (-Real.pi) Real.pi) := by
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
    refine continuous_fst.continuousOn.smul (hcont.comp ?_ fun p hp ↦ ?_)
    · exact (TauCeti.contDiff_add_polarCoord_symm (n := 0) c).continuous.continuousOn
    · have hmem := TauCeti.add_polarCoord_symm_mem_annulus c le_rfl hp.1
      simpa [mem_closedBall, dist_eq_norm] using hmem.2
  rw [setIntegral_prod _ hint_p, integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
  simp_rw [TauCeti.add_polarCoord_symm_eq_circleMap, smul_eq_mul, integral_const_mul]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hper : Function.Periodic (fun θ : ℝ ↦ f (circleMap c r θ)) (2 * Real.pi) :=
    fun θ ↦ by simp [periodic_circleMap c r θ]
  have := hper.intervalIntegral_add_eq (-Real.pi) 0
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using this

private theorem continuousOn_poissonHolDerivSeries_sq {g : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hg : ContDiff ℝ 3 (fun θ : ℝ ↦ g (circleMap c ρ θ))) :
    ContinuousOn (fun z : ℂ ↦ ‖poissonHolDerivSeries g c ρ z‖ ^ 2) (closedBall c ρ) := by
  obtain ⟨M, hM0, hM⟩ := norm_circleFourierCoeff_le_of_contDiff_three hg
  have hsumm : Summable (fun n : ℕ ↦ (2 * M / ρ) * (1 / ((n.succ : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).mul_left _
  have hc : ContinuousOn (poissonHolDerivSeries g c ρ) (closedBall c ρ) :=
    continuousOn_tsum (fun n ↦ by fun_prop) hsumm fun n w hw ↦ by
      have hq : ‖(w - c) / ρ‖ ≤ 1 := by
        rw [norm_div, Complex.norm_of_nonneg hρ.le, div_le_one hρ]
        simpa [mem_closedBall, dist_eq_norm] using hw
      rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_natCast,
        Complex.norm_of_nonneg hρ.le, norm_pow]
      have hc := hM (n + 1 : ℤ) (by positivity)
      rw [abs_intCast_add_one n] at hc
      have hpow : ‖(w - c) / ρ‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hq
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      calc 2 * ((n + 1 : ℕ) : ℝ) / ρ * ‖circleFourierCoeff g c ρ (n + 1 : ℤ)‖ *
            ‖(w - c) / ρ‖ ^ n
          ≤ 2 * ((n + 1 : ℕ) : ℝ) / ρ * (M / ((n + 1 : ℕ) : ℝ) ^ 3) * 1 := by gcongr
        _ = (2 * M / ρ) * (1 / ((n.succ : ℕ) : ℝ) ^ 2) := by
            push_cast; field_simp [hρ.ne', hpos.ne']
  exact hc.norm.pow 2

private theorem poissonHolDerivSeries_radial_energy_eq {g : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hg : ContDiff ℝ 3 (fun θ : ℝ ↦ g (circleMap c ρ θ))) :
    ∫ r in Ioc 0 ρ, ∑' n : ℕ, r * ((8 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / ρ ^ 2) *
        ‖circleFourierCoeff g c ρ (n + 1 : ℤ)‖ ^ 2 * (r / ρ) ^ (2 * n)) =
      ∑' n : ℕ, 4 * Real.pi * ((n + 1 : ℕ) : ℝ) * ‖circleFourierCoeff g c ρ (n + 1 : ℤ)‖ ^ 2 := by
  let a : ℤ → ℂ := circleFourierCoeff g c ρ
  obtain ⟨M, hM0, hM⟩ := norm_circleFourierCoeff_le_of_contDiff_three hg
  have hdom_summ : Summable (fun n : ℕ ↦ 8 * Real.pi * M ^ 2 / ρ * (1 / ((n.succ : ℕ) : ℝ) ^ 4)) :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 4)).comp_injective
      Nat.succ_injective).mul_left _
  let f_term : ℕ → ℝ → ℝ := fun n r ↦ r * ((8 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / ρ ^ 2) *
    ‖a (n + 1 : ℤ)‖ ^ 2 * (r / ρ) ^ (2 * n))
  have hf_cont (n : ℕ) : Continuous (f_term n) := by fun_prop
  have hf_int (n : ℕ) : IntegrableOn (f_term n) (Ioc 0 ρ) :=
    (hf_cont n).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf_norm_le (n : ℕ) : ∫ r in Ioc 0 ρ, ‖f_term n r‖ ≤
      ρ * (8 * Real.pi * M ^ 2 / ρ * (1 / ((n.succ : ℕ) : ℝ) ^ 4)) := by
    calc ∫ r in Ioc 0 ρ, ‖f_term n r‖
        ≤ ∫ _ in Ioc 0 ρ, 8 * Real.pi * M ^ 2 / ρ * (1 / ((n.succ : ℕ) : ℝ) ^ 4) := by
          refine setIntegral_mono_on (hf_int n).norm
            (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioc fun r hr ↦ ?_
          have hc := hM (n + 1 : ℤ) (by positivity)
          rw [abs_intCast_add_one n] at hc
          have hpow : (r / ρ) ^ (2 * n) ≤ 1 :=
            pow_le_one₀ (div_nonneg hr.1.le hρ.le) ((div_le_one hρ).mpr hr.2)
          have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
          have hnn : 0 ≤ f_term n r :=
            mul_nonneg hr.1.le (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
              (pow_nonneg (div_nonneg hr.1.le hρ.le) _))
          rw [Real.norm_of_nonneg hnn]
          calc r * ((8 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / ρ ^ 2) * ‖a (n + 1 : ℤ)‖ ^ 2 *
                  (r / ρ) ^ (2 * n))
              ≤ ρ * ((8 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / ρ ^ 2) *
                  (M / ((n + 1 : ℕ) : ℝ) ^ 3) ^ 2 * 1) := by
                gcongr
                · exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
                    (pow_nonneg (div_nonneg hr.1.le hρ.le) _)
                · exact hr.2
                · exact pow_nonneg (div_nonneg hr.1.le hρ.le) _
            _ = 8 * Real.pi * M ^ 2 / ρ * (1 / ((n.succ : ℕ) : ℝ) ^ 4) := by
                push_cast; field_simp [hρ.ne', hpos.ne']
      _ = ρ * (8 * Real.pi * M ^ 2 / ρ * (1 / ((n.succ : ℕ) : ℝ) ^ 4)) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hρ.le, sub_zero]
  have hnsum : Summable (fun n : ℕ ↦ ∫ r in Ioc 0 ρ, ‖f_term n r‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hf_norm_le (hdom_summ.mul_left ρ)
  have hswap := MeasureTheory.integral_tsum (fun n ↦ (hf_int n).aestronglyMeasurable) (by
    have h1 : (∑' n : ℕ, ∫⁻ r in Ioc 0 ρ, ‖f_term n r‖ₑ) =
        ∑' n : ℕ, ENNReal.ofReal (∫ r in Ioc 0 ρ, ‖f_term n r‖) :=
      tsum_congr fun n ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hf_int n)).symm
    rw [h1, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnsum]
    exact ENNReal.ofReal_ne_top)
  rw [hswap]
  refine tsum_congr fun n ↦ ?_
  have heq : f_term n = fun r : ℝ ↦ ((8 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / ρ ^ (2 * n + 2)) *
      ‖a (n + 1 : ℤ)‖ ^ 2) * r ^ (2 * n + 1) := by
    ext r; dsimp only [f_term]; rw [div_pow]; field_simp [hρ.ne']; ring
  rw [heq, integral_const_mul, ← intervalIntegral.integral_of_le hρ.le, integral_pow]
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  push_cast; field_simp [hρ.ne', hpos.ne']; ring

/-- **Parseval energy inequality for the planar Poisson integral**:
`∫_{ball c ρ} (∂₁ H² + ∂₂ H²) ≤ ∫_0^{2π} (deriv (g ∘ circleMap c ρ) θ)²`. -/
private theorem energy_planarPoissonIntegral_le {g : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hg : ContDiff ℝ 3 (fun θ : ℝ ↦ g (circleMap c ρ θ))) :
    ∫ z in ball c ρ,
        (fderiv ℝ (planarPoissonIntegral g c ρ) z 1 ^ 2 +
          fderiv ℝ (planarPoissonIntegral g c ρ) z I ^ 2) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (fun t : ℝ ↦ g (circleMap c ρ t)) θ) ^ 2 := by
  let Hhol := poissonHolSeries g c ρ
  let Hder := poissonHolDerivSeries g c ρ
  let a : ℤ → ℂ := circleFourierCoeff g c ρ
  have hnorm_eq : ∀ z ∈ ball c ρ,
      fderiv ℝ (planarPoissonIntegral g c ρ) z 1 ^ 2 +
        fderiv ℝ (planarPoissonIntegral g c ρ) z I ^ 2 = ‖Hder z‖ ^ 2 := by
    intro z hz
    have hev : planarPoissonIntegral g c ρ =ᶠ[𝓝 z] (⇑Complex.reCLM ∘ Hhol) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (re_poissonHolSeries_eq_planarPoissonIntegral hρ hg hw).symm
    have hd : HasDerivAt Hhol (Hder z) z := hasDerivAt_poissonHolSeries hρ hg hz
    have hfre := Complex.reCLM.hasFDerivAt.comp z (hd.hasFDerivAt.restrictScalars ℝ)
    rw [hev.fderiv_eq, hfre.fderiv]
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
    ring
  rw [setIntegral_congr_fun measurableSet_ball hnorm_eq]
  have hcont_Hder : ContinuousOn (fun z : ℂ ↦ ‖Hder z‖ ^ 2) (closedBall c ρ) :=
    continuousOn_poissonHolDerivSeries_sq hρ hg
  rw [integral_ball_eq_polar_Ioc hcont_Hder,
    setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      rw [poissonHolDerivSeries_circle_parseval hρ hg hr, ← tsum_mul_left],
    poissonHolDerivSeries_radial_energy_eq hρ hg]
  -- Compare with Parseval of `deriv (fun t ↦ g (circleMap c ρ t))`.
  obtain ⟨M, hM0, hM⟩ := norm_circleFourierCoeff_le_of_contDiff_three hg
  let dg : ℝ → ℂ := deriv (fun t : ℝ ↦ (g (circleMap c ρ t) : ℂ))
  have hdg_cont : Continuous dg :=
    (Complex.ofRealCLM.contDiff.comp hg).continuous_deriv (by norm_num)
  have hdg_L2 : MemLp dg 2 (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    memLp_two_of_continuous_Ioc hdg_cont
  have hdg_parse := hasSum_sq_fourierCoeffOn Real.two_pi_pos hdg_L2
  have hdg_eq := hdg_parse.tsum_eq
  rw [sub_zero] at hdg_eq
  have hdg_norm : ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (fun t : ℝ ↦ g (circleMap c ρ t)) θ) ^ 2 =
      2 * Real.pi * ∑' n : ℤ, ‖fourierCoeffOn Real.two_pi_pos dg n‖ ^ 2 := by
    have hnorm_eq_d (θ : ℝ) : ‖dg θ‖ ^ 2 = (deriv (fun t : ℝ ↦ g (circleMap c ρ t)) θ) ^ 2 := by
      dsimp only [dg]
      have hd : HasDerivAt (fun t : ℝ ↦ g (circleMap c ρ t))
          (deriv (fun t : ℝ ↦ g (circleMap c ρ t)) θ) θ :=
        (hg.differentiable (by norm_num) θ).hasDerivAt
      rw [hd.ofReal_comp.deriv]
      simp [Complex.norm_real, sq_abs]
    rw [← intervalIntegral.integral_congr fun θ _ ↦ hnorm_eq_d θ,
      hdg_eq, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  rw [hdg_norm]
  have hfc_dg (n : ℤ) : ‖fourierCoeffOn Real.two_pi_pos dg n‖ ^ 2 = (n : ℝ) ^ 2 * ‖a n‖ ^ 2 := by
    have hcd1 : ContDiff ℝ 1 (fun t : ℝ ↦ (g (circleMap c ρ t) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp hg).of_le (by norm_num)
    have hper1 : Function.Periodic (fun t : ℝ ↦ (g (circleMap c ρ t) : ℂ)) (2 * Real.pi) :=
      fun t ↦ by simp [periodic_circleMap c ρ t]
    rw [show dg = deriv (fun t : ℝ ↦ (g (circleMap c ρ t) : ℂ)) from rfl,
      fourierCoeffOn_deriv_of_periodic hcd1 hper1 n, norm_mul, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
    rfl
  have hsumm_int : Summable (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖a n‖ ^ 2) :=
    hdg_parse.summable.congr hfc_dg
  simp_rw [hfc_dg]
  rw [tsum_int_eq_zero_add_tsum_pnat hsumm_int]
  have h0 : ((0 : ℤ) : ℝ) ^ 2 * ‖a 0‖ ^ 2 = 0 := by simp
  rw [h0, zero_add]
  have hsym (n : ℕ+) : (((-(n : ℤ)) : ℤ) : ℝ) ^ 2 * ‖a (-(n : ℤ))‖ ^ 2 =
      ((n : ℤ) : ℝ) ^ 2 * ‖a (n : ℤ)‖ ^ 2 := by
    dsimp only [a]
    rw [circleFourierCoeff_neg hg.continuous, RCLike.norm_conj]; push_cast; ring
  have hpos_summ : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * ‖a (n + 1 : ℤ)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 4)).comp_injective
        Nat.succ_injective).mul_left (M ^ 2))
    have hc := hM (n + 1 : ℤ) (by positivity)
    rw [abs_intCast_add_one n] at hc
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    calc ((n + 1 : ℕ) : ℝ) ^ 2 * ‖a (n + 1 : ℤ)‖ ^ 2
        ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (M / ((n + 1 : ℕ) : ℝ) ^ 3) ^ 2 := by gcongr
      _ = M ^ 2 * (1 / ((n.succ : ℕ) : ℝ) ^ 4) := by push_cast; field_simp [hpos.ne']
  have hpos_eq : (∑' n : ℕ+, ((n : ℤ) : ℝ) ^ 2 * ‖a (n : ℤ)‖ ^ 2) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * ‖a (n + 1 : ℤ)‖ ^ 2 :=
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ ((n : ℤ) : ℝ) ^ 2 * ‖a (n : ℤ)‖ ^ 2)
  rw [tsum_congr hsym, hpos_eq, ← two_mul, ← mul_assoc,
    show 2 * Real.pi * 2 = 4 * Real.pi by ring, ← tsum_mul_left]
  have hlhs_summ : Summable (fun n : ℕ ↦ 4 * Real.pi * ((n + 1 : ℕ) : ℝ) * ‖a (n + 1 : ℤ)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (hpos_summ.mul_left (4 * Real.pi))
    have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    have hnn : 0 ≤ 4 * Real.pi * ((n + 1 : ℕ) : ℝ) * ‖a (n + 1 : ℤ)‖ ^ 2 := by positivity
    calc 4 * Real.pi * ((n + 1 : ℕ) : ℝ) * ‖a (n + 1 : ℤ)‖ ^ 2
        ≤ (4 * Real.pi * ((n + 1 : ℕ) : ℝ) * ‖a (n + 1 : ℤ)‖ ^ 2) * ((n + 1 : ℕ) : ℝ) :=
          le_mul_of_one_le_right hnn h1
      _ = 4 * Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 * ‖a (n + 1 : ℤ)‖ ^ 2) := by ring
  refine Summable.tsum_le_tsum (fun n ↦ ?_) hlhs_summ (hpos_summ.mul_left (4 * Real.pi))
  have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  have hnn : 0 ≤ 4 * Real.pi * ((n + 1 : ℕ) : ℝ) * ‖a (n + 1 : ℤ)‖ ^ 2 := by positivity
  calc 4 * Real.pi * ((n + 1 : ℕ) : ℝ) * ‖a (n + 1 : ℤ)‖ ^ 2
      ≤ (4 * Real.pi * ((n + 1 : ℕ) : ℝ) * ‖a (n + 1 : ℤ)‖ ^ 2) * ((n + 1 : ℕ) : ℝ) :=
        le_mul_of_one_le_right hnn h1
    _ = 4 * Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 * ‖a (n + 1 : ℤ)‖ ^ 2) := by ring

end PoissonFourier

/-! ## Section 5: Punctured Green's identity and Morrey energy decay -/

section EnergyDecay

/-- Green's first identity on `ball c ρ` when `u` is `C²` on `ball c ρ` with bounded gradient,
`v` is continuous on `closedBall c ρ`, vanishes on `sphere c ρ`, is `C¹` off `{0}`, and has `L²`
gradient on `ball c ρ`. -/
private theorem integral_grad_inner_eq_neg_integral_mul_laplacian_of_punctured
    {u v : ℂ → ℝ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h0_not_sph : (0 : ℂ) ∉ sphere c ρ)
    (hu_grad_int : IntegrableOn (fun z ↦ ‖fderiv ℝ u z‖ ^ 2) (ball c ρ))
    (hu_lap_int : IntegrableOn (fun z ↦ ‖Δ u z‖) (ball c ρ))
    (hu_bd : ∃ s₀ ∈ Ioo 0 ρ, ∃ B : ℝ, ∀ r ∈ Ioo s₀ ρ, ∀ θ : ℝ,
      |fderiv ℝ u (circleMap c r θ) (Complex.exp (θ * I))| ≤ B)
    (hv_cont : ContinuousOn v (closedBall c ρ))
    (hv_zero : ∀ z ∈ sphere c ρ, v z = 0)
    (hv_cd : ContDiffOn ℝ 1 v (ball c ρ \ {0}))
    (hv_grad_int : IntegrableOn (fun z ↦ ‖fderiv ℝ v z‖ ^ 2) (ball c ρ))
    (hu_smooth_off : ContDiffOn ℝ 2 u (ball c ρ \ {0})) :
    ∫ z in ball c ρ, (fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I) =
      -∫ z in ball c ρ, v z * Δ u z := by
  obtain ⟨Mv, hMv⟩ := (isCompact_closedBall c ρ).exists_bound_of_continuousOn hv_cont
  have hMv0 : 0 ≤ Mv := (norm_nonneg _).trans (hMv c (mem_closedBall_self hρ.le))
  have hΔ_cont_off : ContinuousOn (Δ u) (ball c ρ \ {0}) := by
    have h1 : ContinuousOn (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 +
        fderiv ℝ (fun w ↦ fderiv ℝ u w I) z I) (ball c ρ \ {0}) := by
      have hdf1 : ContDiffOn ℝ 1 (fun w ↦ fderiv ℝ u w 1) (ball c ρ \ {0}) :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn
          (hu_smooth_off.fderiv_of_isOpen ((isOpen_ball.inter isClosed_singleton.isOpen_compl)) (m := 1) (by norm_num))
      have hdfI : ContDiffOn ℝ 1 (fun w ↦ fderiv ℝ u w I) (ball c ρ \ {0}) :=
        (ContinuousLinearMap.apply ℝ ℝ I).contDiff.comp_contDiffOn
          (hu_smooth_off.fderiv_of_isOpen ((isOpen_ball.inter isClosed_singleton.isOpen_compl)) (m := 1) (by norm_num))
      have hdd1 := hdf1.fderiv_of_isOpen ((isOpen_ball.inter isClosed_singleton.isOpen_compl)) (m := 0) (by norm_num)
      have hddI := hdfI.fderiv_of_isOpen ((isOpen_ball.inter isClosed_singleton.isOpen_compl)) (m := 0) (by norm_num)
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn hdd1.continuousOn).add
        ((ContinuousLinearMap.apply ℝ ℝ I).continuous.comp_continuousOn hddI.continuousOn)
    refine h1.congr fun z hz ↦ ?_
    have hcd := hu_smooth_off.contDiffAt (((isOpen_ball.inter isClosed_singleton.isOpen_compl)).mem_nhds hz)
    exact laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      ((hcd.fderiv_right (by norm_num)).differentiableAt one_ne_zero)
  have hΔ_meas : AEStronglyMeasurable (Δ u) (volume.restrict (ball c ρ)) := by
    have hsm : AEStronglyMeasurable (Δ u) (volume.restrict (ball c ρ \ {0})) :=
      hΔ_cont_off.aestronglyMeasurable (measurableSet_ball.diff (measurableSet_singleton _))
    have hae : (ball c ρ \ {0} : Set ℂ) =ᵐ[volume] ball c ρ := by
      have h0 : ∀ᵐ z : ℂ, z ≠ 0 := by rw [ae_iff]; simp
      exact h0.mono fun z hz ↦ by simp [hz]
    rwa [Measure.restrict_congr_set hae] at hsm
  have hball_r : ∀ r ∈ Ioo (ρ / 2) ρ, (0 : ℂ) ∉ sphere c r →
      ∫ z in ball c r, (fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I +
          v z * Δ u z) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        v (circleMap c r θ) * fderiv ℝ u (circleMap c r θ) (Complex.exp (θ * I)) * r := by
    intro r hr h0r
    have hr_pos : 0 < r := (half_pos hρ).trans hr.1
    have hcb_sub : closedBall c r ⊆ ball c ρ := closedBall_subset_ball hr.2
    have hstep_eps : ∀ ε ∈ Ioo (0 : ℝ) 1,
        ∫ z in ball c r,
          (logCutoff ε z * (fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I) +
            v z * (fderiv ℝ u z 1 * fderiv ℝ (logCutoff ε) z 1 +
              fderiv ℝ u z I * fderiv ℝ (logCutoff ε) z I) +
            logCutoff ε z * v z * Δ u z) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          logCutoff ε (circleMap c r θ) * v (circleMap c r θ) *
            fderiv ℝ u (circleMap c r θ) (Complex.exp (θ * I)) * r := by
      intro ε hε
      let χ : ℂ → ℝ := logCutoff ε
      let u_reg : ℂ → ℝ := fun z ↦ logCutoff (ε ^ 2 / 4) z * u z
      have hδ : 0 < ε ^ 2 / 4 ∧ ε ^ 2 / 4 < 1 :=
        ⟨div_pos (sq_pos_of_pos hε.1) (by norm_num), by nlinarith [hε.1, hε.2]⟩
      have hsqrt_δ : Real.sqrt (ε ^ 2 / 4) = ε / 2 := by
        rw [show ε ^ 2 / 4 = (ε / 2) ^ 2 by ring, Real.sqrt_sq (half_pos hε.1).le]
      have hu_reg_cd : ∀ z ∈ closedBall c r, ContDiffAt ℝ 2 u_reg z := by
        intro z hz
        by_cases hzn : ‖z‖ < ε ^ 2 / 4
        · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hzn)] with w hw
          simp [u_reg, logCutoff_eq_zero_of_norm_le hδ.1 hδ.2 (mem_ball_zero_iff.mp hw).le]
        · have hz0 : z ≠ 0 := fun h ↦ hzn (by simp [h, hδ.1])
          exact ((contDiff_logCutoff hδ.1 hδ.2).contDiffAt.of_le (by simp)).mul
            (hu_smooth_off.contDiffAt (((isOpen_ball.inter isClosed_singleton.isOpen_compl)).mem_nhds ⟨hcb_sub hz, hz0⟩))
      have hv_reg_cd : ∀ z ∈ closedBall c r, ContDiffAt ℝ 1 (fun w ↦ χ w * v w) z := by
        intro z hz
        by_cases hzn : ‖z‖ < ε
        · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hzn)] with w hw
          simp [χ, logCutoff_eq_zero_of_norm_le hε.1 hε.2 (mem_ball_zero_iff.mp hw).le]
        · have hz0 : z ≠ 0 := fun h ↦ hzn (by simp [h, hε.1])
          exact ((contDiff_logCutoff hε.1 hε.2).contDiffAt.of_le (by simp)).mul
            (hv_cd.contDiffAt (((isOpen_ball.inter isClosed_singleton.isOpen_compl)).mem_nhds ⟨hcb_sub hz, hz0⟩))
      have hg := green_first_identity_ball hr_pos.le hu_reg_cd hv_reg_cd
      have hcongr_lhs : ∀ z ∈ ball c r,
          fderiv ℝ u_reg z 1 * fderiv ℝ (fun w ↦ χ w * v w) z 1 +
            fderiv ℝ u_reg z I * fderiv ℝ (fun w ↦ χ w * v w) z I +
            (χ z * v z) * Δ u_reg z =
          χ z * (fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I) +
            v z * (fderiv ℝ u z 1 * fderiv ℝ χ z 1 + fderiv ℝ u z I * fderiv ℝ χ z I) +
            χ z * v z * Δ u z := by
        intro z hz
        by_cases hzn : ‖z‖ < ε
        · have hχ_ev : (fun w ↦ χ w * v w) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
            filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hzn)] with w hw
            simp [χ, logCutoff_eq_zero_of_norm_le hε.1 hε.2 (mem_ball_zero_iff.mp hw).le]
          have hχ0 : χ z = 0 := logCutoff_eq_zero_of_norm_le hε.1 hε.2 hzn.le
          have hχ_f : fderiv ℝ χ z = 0 := by
            have hev : χ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
              filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hzn)] with w hw
              exact logCutoff_eq_zero_of_norm_le hε.1 hε.2 (mem_ball_zero_iff.mp hw).le
            rw [hev.fderiv_eq, fderiv_const_apply]
          rw [hχ_ev.fderiv_eq, fderiv_const_apply, hχ0, hχ_f]
          simp
        · push Not at hzn
          have hgt : Real.sqrt (ε ^ 2 / 4) < ‖z‖ := by linarith [hsqrt_δ, hε.1]
          have hz0 : z ≠ 0 := norm_pos_iff.mp (hε.1.trans_le hzn)
          have hu_ev : u_reg =ᶠ[𝓝 z] u := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
            simp [u_reg, logCutoff_eq_one_of_sqrt_le_norm hδ.1 hδ.2 (le_of_lt hw)]
          have hΔ_eq : Δ u_reg z = Δ u z := by
            have hd1 : fderiv ℝ u_reg =ᶠ[𝓝 z] fderiv ℝ u := by
              filter_upwards [eventually_eventually_nhds.mpr hu_ev] with w hw
              exact Filter.EventuallyEq.fderiv_eq hw
            have hd2_1 : fderiv ℝ (fun w ↦ fderiv ℝ u_reg w 1) z = fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z :=
              Filter.EventuallyEq.fderiv_eq (Filter.Eventually.mono hd1 fun w hw ↦ congrArg (· 1) hw)
            have hd2_I : fderiv ℝ (fun w ↦ fderiv ℝ u_reg w I) z = fderiv ℝ (fun w ↦ fderiv ℝ u w I) z :=
              Filter.EventuallyEq.fderiv_eq (Filter.Eventually.mono hd1 fun w hw ↦ congrArg (· I) hw)
            rw [laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
              (((hu_reg_cd z (ball_subset_closedBall hz)).fderiv_right (by norm_num)).differentiableAt one_ne_zero),
              laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
              (((hu_smooth_off.contDiffAt (((isOpen_ball.inter isClosed_singleton.isOpen_compl)).mem_nhds
                ⟨hcb_sub (ball_subset_closedBall hz), hz0⟩)).fderiv_right (by norm_num)).differentiableAt one_ne_zero),
              hd2_1, hd2_I]
          have hχd : DifferentiableAt ℝ χ z := (contDiff_logCutoff hε.1 hε.2).differentiable (by simp) z
          have hvd : DifferentiableAt ℝ v z :=
            (hv_cd.contDiffAt (((isOpen_ball.inter isClosed_singleton.isOpen_compl)).mem_nhds
              ⟨hcb_sub (ball_subset_closedBall hz), hz0⟩)).differentiableAt one_ne_zero
          have hprod : fderiv ℝ (fun w ↦ χ w * v w) z = χ z • fderiv ℝ v z + v z • fderiv ℝ χ z :=
            (hχd.hasFDerivAt.mul hvd.hasFDerivAt).fderiv
          rw [hu_ev.fderiv_eq, hΔ_eq, hprod]
          simp only [add_apply, smul_apply, smul_eq_mul]
          ring
      have hcongr_rhs : ∀ θ : ℝ,
          χ (circleMap c r θ) * v (circleMap c r θ) *
            fderiv ℝ u_reg (circleMap c r θ) (Complex.exp (θ * I)) * r =
          χ (circleMap c r θ) * v (circleMap c r θ) *
            fderiv ℝ u (circleMap c r θ) (Complex.exp (θ * I)) * r := by
        intro θ
        by_cases hzn : ‖circleMap c r θ‖ < ε
        · simp [χ, logCutoff_eq_zero_of_norm_le hε.1 hε.2 hzn.le]
        · push Not at hzn
          have hgt : Real.sqrt (ε ^ 2 / 4) < ‖circleMap c r θ‖ := by linarith [hsqrt_δ, hε.1]
          have hu_ev : u_reg =ᶠ[𝓝 (circleMap c r θ)] u := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
            simp [u_reg, logCutoff_eq_one_of_sqrt_le_norm hδ.1 hδ.2 (le_of_lt hw)]
          rw [hu_ev.fderiv_eq]
      rw [setIntegral_congr_fun measurableSet_ball hcongr_lhs,
        intervalIntegral.integral_congr fun θ _ ↦ hcongr_rhs θ] at hg
      exact hg
    -- Let `ε → 0⁺` in `hstep_eps`.
    have hlim_rhs : Tendsto (fun ε : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        logCutoff ε (circleMap c r θ) * v (circleMap c r θ) *
          fderiv ℝ u (circleMap c r θ) (Complex.exp (θ * I)) * r)
        (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi),
          v (circleMap c r θ) * fderiv ℝ u (circleMap c r θ) (Complex.exp (θ * I)) * r)) := by
      obtain ⟨d, hd, hdb⟩ : ∃ d > 0, ∀ θ : ℝ, d ≤ ‖circleMap c r θ‖ := by
        refine ⟨|‖c‖ - r|, abs_pos.mpr (fun h ↦ h0r (by
          rw [mem_sphere, dist_eq_norm, zero_sub, norm_neg]; linarith [sub_eq_zero.mp h])), fun θ ↦ ?_⟩
        have h1 : |‖c‖ - r| = |‖c‖ - ‖circleMap 0 r θ‖| := by
          rw [norm_circleMap_zero, abs_of_pos hr_pos]
        rw [h1, show circleMap c r θ = c + circleMap 0 r θ by simp [circleMap]]
        have := abs_norm_sub_norm_le c (-(circleMap 0 r θ))
        simpa [sub_neg_eq_add, norm_neg] using this
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (sq_pos_of_pos hd))] with ε hε
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hsqrt_le : Real.sqrt ε ≤ d := by
        calc Real.sqrt ε ≤ Real.sqrt (d ^ 2) := Real.sqrt_le_sqrt (hε.2.le.trans (min_le_right _ _))
          _ = d := Real.sqrt_sq hd.le
      rw [logCutoff_eq_one_of_sqrt_le_norm hε.1 (hε.2.trans_le (min_le_left _ _))
        (hsqrt_le.trans (hdb θ)), one_mul]
    have hgrad_inner_int : IntegrableOn
        (fun z ↦ fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I) (ball c r) := by
      refine Integrable.mono' ((hu_grad_int.mono_set (ball_subset_ball hr.2.le)).add
        (hv_grad_int.mono_set (ball_subset_ball hr.2.le))) ?_ ?_
      · have hmu : AEStronglyMeasurable (fderiv ℝ u) (volume.restrict (ball c r)) :=
          (measurable_fderiv ℝ u).aestronglyMeasurable
        have hmv : AEStronglyMeasurable (fderiv ℝ v) (volume.restrict (ball c r)) :=
          (measurable_fderiv ℝ v).aestronglyMeasurable
        exact (((ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp_aestronglyMeasurable hmu).mul
          ((ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp_aestronglyMeasurable hmv)).add
          (((ContinuousLinearMap.apply ℝ ℝ I).continuous.comp_aestronglyMeasurable hmu).mul
          ((ContinuousLinearMap.apply ℝ ℝ I).continuous.comp_aestronglyMeasurable hmv))
      · refine ae_of_all _ fun z ↦ ?_
        have h1 : |fderiv ℝ u z 1| ≤ ‖fderiv ℝ u z‖ := by simpa using (fderiv ℝ u z).le_opNorm 1
        have h2 : |fderiv ℝ v z 1| ≤ ‖fderiv ℝ v z‖ := by simpa using (fderiv ℝ v z).le_opNorm 1
        have h3 : |fderiv ℝ u z I| ≤ ‖fderiv ℝ u z‖ := by simpa using (fderiv ℝ u z).le_opNorm I
        have h4 : |fderiv ℝ v z I| ≤ ‖fderiv ℝ v z‖ := by simpa using (fderiv ℝ v z).le_opNorm I
        calc ‖fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I‖
            ≤ |fderiv ℝ u z 1| * |fderiv ℝ v z 1| + |fderiv ℝ u z I| * |fderiv ℝ v z I| := by
              rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ ‖fderiv ℝ u z‖ * ‖fderiv ℝ v z‖ + ‖fderiv ℝ u z‖ * ‖fderiv ℝ v z‖ := by gcongr
          _ ≤ ‖fderiv ℝ u z‖ ^ 2 + ‖fderiv ℝ v z‖ ^ 2 := by
              nlinarith [sq_nonneg (‖fderiv ℝ u z‖ - ‖fderiv ℝ v z‖)]
    have hvlap_int : IntegrableOn (fun z ↦ v z * Δ u z) (ball c r) := by
      refine Integrable.mono' ((hu_lap_int.mono_set (ball_subset_ball hr.2.le)).const_mul Mv) ?_ ?_
      · exact ((hv_cont.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hr.2.le))).aestronglyMeasurable
          measurableSet_ball).mul (hΔ_meas.mono_measure (Measure.restrict_mono (ball_subset_ball hr.2.le) le_rfl))
      · refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hMv z (hcb_sub (ball_subset_closedBall hz) |> ball_subset_closedBall))
          (norm_nonneg _)
    have hlim_cross : Tendsto (fun ε : ℝ ↦ ∫ z in ball c r,
        v z * (fderiv ℝ u z 1 * fderiv ℝ (logCutoff ε) z 1 +
          fderiv ℝ u z I * fderiv ℝ (logCutoff ε) z I)) (𝓝[>] 0) (𝓝 0) := by
      let Eu : ℝ := ∫ z in ball c r, ‖fderiv ℝ u z‖ ^ 2
      have hEu0 : 0 ≤ Eu := integral_nonneg fun _ ↦ sq_nonneg _
      have hbound : ∀ ε ∈ Ioo (0 : ℝ) 1,
          ‖∫ z in ball c r, v z * (fderiv ℝ u z 1 * fderiv ℝ (logCutoff ε) z 1 +
            fderiv ℝ u z I * fderiv ℝ (logCutoff ε) z I)‖ ≤
          2 * Mv * Real.sqrt Eu * Real.sqrt (∫ z : ℂ, ‖fderiv ℝ (logCutoff ε) z‖ ^ 2) := by
        intro ε hε
        have hint_u : IntegrableOn (fun z ↦ ‖fderiv ℝ u z‖ ^ 2) (ball c r) :=
          hu_grad_int.mono_set (ball_subset_ball hr.2.le)
        have hint_χ : IntegrableOn (fun z ↦ ‖fderiv ℝ (logCutoff ε) z‖ ^ 2) (ball c r) :=
          (integrableOn_norm_sq_fderiv_logCutoff hε.1 hε.2).mono_set (subset_univ _)
        have hpt (z : ℂ) (hz : z ∈ ball c r) :
            ‖v z * (fderiv ℝ u z 1 * fderiv ℝ (logCutoff ε) z 1 +
              fderiv ℝ u z I * fderiv ℝ (logCutoff ε) z I)‖ ≤
            2 * Mv * (‖fderiv ℝ u z‖ * ‖fderiv ℝ (logCutoff ε) z‖) := by
          have hvz : ‖v z‖ ≤ Mv := hMv z (ball_subset_closedBall (hcb_sub (ball_subset_closedBall hz)))
          have h1 : |fderiv ℝ u z 1| ≤ ‖fderiv ℝ u z‖ := by simpa using (fderiv ℝ u z).le_opNorm 1
          have h2 : |fderiv ℝ (logCutoff ε) z 1| ≤ ‖fderiv ℝ (logCutoff ε) z‖ := by
            simpa using (fderiv ℝ (logCutoff ε) z).le_opNorm 1
          have h3 : |fderiv ℝ u z I| ≤ ‖fderiv ℝ u z‖ := by simpa using (fderiv ℝ u z).le_opNorm I
          have h4 : |fderiv ℝ (logCutoff ε) z I| ≤ ‖fderiv ℝ (logCutoff ε) z‖ := by
            simpa using (fderiv ℝ (logCutoff ε) z).le_opNorm I
          rw [norm_mul, Real.norm_eq_abs (fderiv ℝ u z 1 * _ + _)]
          calc ‖v z‖ * |fderiv ℝ u z 1 * fderiv ℝ (logCutoff ε) z 1 +
                fderiv ℝ u z I * fderiv ℝ (logCutoff ε) z I|
              ≤ Mv * (|fderiv ℝ u z 1| * |fderiv ℝ (logCutoff ε) z 1| +
                  |fderiv ℝ u z I| * |fderiv ℝ (logCutoff ε) z I|) := by
                gcongr
                exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
            _ ≤ Mv * (‖fderiv ℝ u z‖ * ‖fderiv ℝ (logCutoff ε) z‖ +
                  ‖fderiv ℝ u z‖ * ‖fderiv ℝ (logCutoff ε) z‖) := by gcongr
            _ = 2 * Mv * (‖fderiv ℝ u z‖ * ‖fderiv ℝ (logCutoff ε) z‖) := by ring
        have hcs : ∫ z in ball c r, ‖fderiv ℝ u z‖ * ‖fderiv ℝ (logCutoff ε) z‖ ≤
            Real.sqrt Eu * Real.sqrt (∫ z in ball c r, ‖fderiv ℝ (logCutoff ε) z‖ ^ 2) := by
          have hm1 : MemLp (fun z ↦ ‖fderiv ℝ u z‖) (ENNReal.ofReal 2) (volume.restrict (ball c r)) := by
            rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq (measurable_fderiv ℝ u).aestronglyMeasurable.norm]
            exact hint_u
          have hm2 : MemLp (fun z ↦ ‖fderiv ℝ (logCutoff ε) z‖) (ENNReal.ofReal 2) (volume.restrict (ball c r)) := by
            rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq ((contDiff_logCutoff hε.1 hε.2).continuous_fderiv (by simp)).norm.aestronglyMeasurable]
            exact hint_χ
          simpa [Eu, Real.rpow_two, Real.sqrt_eq_rpow] using
            integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
              Real.HolderConjugate.two_two (ae_of_all _ fun _ ↦ norm_nonneg _)
              (ae_of_all _ fun _ ↦ norm_nonneg _) hm1 hm2
        calc ‖∫ z in ball c r, v z * (fderiv ℝ u z 1 * fderiv ℝ (logCutoff ε) z 1 +
                fderiv ℝ u z I * fderiv ℝ (logCutoff ε) z I)‖
            ≤ ∫ z in ball c r, ‖v z * (fderiv ℝ u z 1 * fderiv ℝ (logCutoff ε) z 1 +
                fderiv ℝ u z I * fderiv ℝ (logCutoff ε) z I)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ z in ball c r, 2 * Mv * (‖fderiv ℝ u z‖ * ‖fderiv ℝ (logCutoff ε) z‖) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) ?_
                (ae_restrict_of_forall_mem measurableSet_ball hpt)
              exact ((hint_u.add hint_χ).mono'
                (((measurable_fderiv ℝ u).aestronglyMeasurable.norm.mul
                  ((contDiff_logCutoff hε.1 hε.2).continuous_fderiv (by simp)).norm.aestronglyMeasurable))
                (ae_of_all _ fun z ↦ by
                  change ‖‖fderiv ℝ u z‖ * ‖fderiv ℝ (logCutoff ε) z‖‖ ≤
                    ‖fderiv ℝ u z‖ ^ 2 + ‖fderiv ℝ (logCutoff ε) z‖ ^ 2
                  rw [Real.norm_of_nonneg (by positivity)]
                  nlinarith [sq_nonneg (‖fderiv ℝ u z‖ - ‖fderiv ℝ (logCutoff ε) z‖)])).const_mul _
          _ = 2 * Mv * ∫ z in ball c r, ‖fderiv ℝ u z‖ * ‖fderiv ℝ (logCutoff ε) z‖ :=
              integral_const_mul _ _
          _ ≤ 2 * Mv * (Real.sqrt Eu * Real.sqrt (∫ z in ball c r, ‖fderiv ℝ (logCutoff ε) z‖ ^ 2)) := by
              gcongr
          _ ≤ 2 * Mv * Real.sqrt Eu * Real.sqrt (∫ z : ℂ, ‖fderiv ℝ (logCutoff ε) z‖ ^ 2) := by
              rw [show 2 * Mv * (Real.sqrt Eu * Real.sqrt (∫ z in ball c r, ‖fderiv ℝ (logCutoff ε) z‖ ^ 2)) =
                  2 * Mv * Real.sqrt Eu * Real.sqrt (∫ z in ball c r, ‖fderiv ℝ (logCutoff ε) z‖ ^ 2) by ring]
              refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
              exact setIntegral_le_integral
                (integrableOn_univ.mp (integrableOn_norm_sq_fderiv_logCutoff hε.1 hε.2))
                (ae_of_all _ fun _ ↦ sq_nonneg _)
      refine squeeze_zero_norm' (a := fun ε : ℝ ↦
        2 * Mv * Real.sqrt Eu * Real.sqrt (∫ z : ℂ, ‖fderiv ℝ (logCutoff ε) z‖ ^ 2)) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
        exact hbound ε hε
      · have hsq0 : Tendsto (fun ε : ℝ ↦ Real.sqrt (∫ z : ℂ, ‖fderiv ℝ (logCutoff ε) z‖ ^ 2))
            (𝓝[>] 0) (𝓝 0) := by
          simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp
            tendsto_integral_norm_sq_fderiv_logCutoff
        simpa using hsq0.const_mul (2 * Mv * Real.sqrt Eu)
    have hlim_main : Tendsto (fun ε : ℝ ↦ ∫ z in ball c r,
        logCutoff ε z * (fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I +
          v z * Δ u z)) (𝓝[>] 0)
        (𝓝 (∫ z in ball c r,
          (fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I + v z * Δ u z))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun z ↦ ‖fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I + v z * Δ u z‖)
        ?_ ?_ (hgrad_inner_int.add hvlap_int).norm ?_
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
        exact ((contDiff_logCutoff hε.1 hε.2).continuous.aestronglyMeasurable).mul
          (hgrad_inner_int.add hvlap_int).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε _
        refine ae_of_all _ fun z ↦ ?_
        rw [norm_mul, Real.norm_of_nonneg (logCutoff_nonneg ε z)]
        exact mul_le_of_le_one_left (norm_nonneg _) (logCutoff_le_one ε z)
      · filter_upwards [ae_restrict_of_ae (show ∀ᵐ z : ℂ, z ≠ 0 by rw [ae_iff]; simp)] with z hz0
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (sq_pos_of_pos (norm_pos_iff.mpr hz0)))] with ε hε
        have hsq : Real.sqrt ε ≤ ‖z‖ := by
          calc Real.sqrt ε ≤ Real.sqrt (‖z‖ ^ 2) :=
                Real.sqrt_le_sqrt (hε.2.le.trans (min_le_right _ _))
            _ = ‖z‖ := Real.sqrt_sq (norm_nonneg z)
        rw [logCutoff_eq_one_of_sqrt_le_norm hε.1 (hε.2.trans_le (min_le_left _ _)) hsq, one_mul]
    have hlim_lhs : Tendsto (fun ε : ℝ ↦ ∫ z in ball c r,
        (logCutoff ε z * (fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I) +
          v z * (fderiv ℝ u z 1 * fderiv ℝ (logCutoff ε) z 1 +
            fderiv ℝ u z I * fderiv ℝ (logCutoff ε) z I) +
          logCutoff ε z * v z * Δ u z)) (𝓝[>] 0)
        (𝓝 (∫ z in ball c r,
          (fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I + v z * Δ u z))) := by
      have heq_f : ∀ ε ∈ Ioo (0 : ℝ) 1,
          (∫ z in ball c r,
            (logCutoff ε z * (fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I) +
              v z * (fderiv ℝ u z 1 * fderiv ℝ (logCutoff ε) z 1 +
                fderiv ℝ u z I * fderiv ℝ (logCutoff ε) z I) +
              logCutoff ε z * v z * Δ u z)) =
          (∫ z in ball c r, logCutoff ε z * (fderiv ℝ u z 1 * fderiv ℝ v z 1 +
              fderiv ℝ u z I * fderiv ℝ v z I + v z * Δ u z)) +
          (∫ z in ball c r, v z * (fderiv ℝ u z 1 * fderiv ℝ (logCutoff ε) z 1 +
              fderiv ℝ u z I * fderiv ℝ (logCutoff ε) z I)) := by
        intro ε hε
        rw [← integral_add]
        · congr 1; funext z; ring
        · refine (hgrad_inner_int.add hvlap_int).norm.mono'
            ((contDiff_logCutoff hε.1 hε.2).continuous.aestronglyMeasurable.mul
              (hgrad_inner_int.add hvlap_int).aestronglyMeasurable)
            (ae_of_all _ fun z ↦ ?_)
          change ‖logCutoff ε z * ((fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I) +
              v z * Δ u z)‖ ≤
            ‖(fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I) + v z * Δ u z‖
          rw [norm_mul, Real.norm_of_nonneg (logCutoff_nonneg ε z)]
          exact mul_le_of_le_one_left (norm_nonneg _) (logCutoff_le_one ε z)
        · have hint_u : IntegrableOn (fun z ↦ ‖fderiv ℝ u z‖ ^ 2) (ball c r) :=
            hu_grad_int.mono_set (ball_subset_ball hr.2.le)
          have hint_χ : IntegrableOn (fun z ↦ ‖fderiv ℝ (logCutoff ε) z‖ ^ 2) (ball c r) :=
            (integrableOn_norm_sq_fderiv_logCutoff hε.1 hε.2).mono_set (subset_univ _)
          refine ((hint_u.add hint_χ).const_mul (2 * Mv)).mono' ?_ ?_
          · exact (hv_cont.mono (ball_subset_closedBall.trans
              (closedBall_subset_closedBall hr.2.le))).aestronglyMeasurable measurableSet_ball |>.mul
              ((((ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp_aestronglyMeasurable
                (measurable_fderiv ℝ u).aestronglyMeasurable).mul
                ((ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp_aestronglyMeasurable
                ((contDiff_logCutoff hε.1 hε.2).continuous_fderiv (by simp)).aestronglyMeasurable)).add
              (((ContinuousLinearMap.apply ℝ ℝ I).continuous.comp_aestronglyMeasurable
                (measurable_fderiv ℝ u).aestronglyMeasurable).mul
                ((ContinuousLinearMap.apply ℝ ℝ I).continuous.comp_aestronglyMeasurable
                ((contDiff_logCutoff hε.1 hε.2).continuous_fderiv (by simp)).aestronglyMeasurable)))
          · refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
            have hvz : ‖v z‖ ≤ Mv := hMv z (ball_subset_closedBall (hcb_sub (ball_subset_closedBall hz)))
            have h1 : |fderiv ℝ u z 1| ≤ ‖fderiv ℝ u z‖ := by simpa using (fderiv ℝ u z).le_opNorm 1
            have h2 : |fderiv ℝ (logCutoff ε) z 1| ≤ ‖fderiv ℝ (logCutoff ε) z‖ := by
              simpa using (fderiv ℝ (logCutoff ε) z).le_opNorm 1
            have h3 : |fderiv ℝ u z I| ≤ ‖fderiv ℝ u z‖ := by simpa using (fderiv ℝ u z).le_opNorm I
            have h4 : |fderiv ℝ (logCutoff ε) z I| ≤ ‖fderiv ℝ (logCutoff ε) z‖ := by
              simpa using (fderiv ℝ (logCutoff ε) z).le_opNorm I
            rw [norm_mul, Real.norm_eq_abs (fderiv ℝ u z 1 * _ + _)]
            calc ‖v z‖ * |fderiv ℝ u z 1 * fderiv ℝ (logCutoff ε) z 1 +
                  fderiv ℝ u z I * fderiv ℝ (logCutoff ε) z I|
                ≤ Mv * (‖fderiv ℝ u z‖ * ‖fderiv ℝ (logCutoff ε) z‖ +
                    ‖fderiv ℝ u z‖ * ‖fderiv ℝ (logCutoff ε) z‖) := by
                  gcongr
                  exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; gcongr)
              _ ≤ 2 * Mv * (‖fderiv ℝ u z‖ ^ 2 + ‖fderiv ℝ (logCutoff ε) z‖ ^ 2) := by
                  nlinarith [sq_nonneg (‖fderiv ℝ u z‖ - ‖fderiv ℝ (logCutoff ε) z‖)]
      refine (hlim_main.add hlim_cross).congr' ?_ |> fun h ↦ by simpa using h
      filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
      exact (heq_f ε hε).symm
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun ε hε ↦ (hstep_eps ε hε).symm))
  -- Step 2: Let `r → ρ⁻`.
  obtain ⟨s₀, hs₀, Bu, hBu⟩ := hu_bd
  have hBu0 : 0 ≤ max Bu 0 := le_max_right _ _
  have hbd_zero : Tendsto (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      v (circleMap c r θ) * fderiv ℝ u (circleMap c r θ) (Complex.exp (θ * I)) * r)
      (𝓝[<] ρ) (𝓝 0) := by
    have hunif := (isCompact_closedBall c ρ).uniformContinuousOn_of_continuous hv_cont
    rw [Metric.uniformContinuousOn_iff] at hunif
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let δv : ℝ := ε / (2 * Real.pi * ρ * (max Bu 0 + 1))
    have hδv : 0 < δv := by positivity
    obtain ⟨δ, hδ, hδ_uc⟩ := hunif δv hδv
    refine ⟨min δ (min (ρ / 2) (ρ - s₀)),
      lt_min hδ (lt_min (half_pos hρ) (sub_pos.mpr hs₀.2)), fun r hr_lt hdist ↦ ?_⟩
    have hρ_sub_r : ρ - r < min δ (min (ρ / 2) (ρ - s₀)) := by
      simpa [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hr_lt)] using hdist
    have hr_gt : ρ / 2 < r := by linarith [hρ_sub_r.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
    have hr_gt_s₀ : s₀ < r := by linarith [hρ_sub_r.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
    have hr_pos : 0 < r := (half_pos hρ).trans hr_gt
    rw [Real.dist_eq, sub_zero]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := δv * max Bu 0 * ρ)
      (f := fun θ : ℝ ↦ v (circleMap c r θ) * fderiv ℝ u (circleMap c r θ) (Complex.exp (θ * I)) * r)
      (a := 0) (b := 2 * Real.pi) fun θ _ ↦ by
        have hz_r : circleMap c r θ ∈ closedBall c ρ := by
          simp [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
            abs_of_pos hr_pos, hr_lt.le]
        have hz_ρ : circleMap c ρ θ ∈ closedBall c ρ := by
          simp [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
            abs_of_pos hρ]
        have hdist_z : dist (circleMap c r θ) (circleMap c ρ θ) < δ := by
          have : dist (circleMap c r θ) (circleMap c ρ θ) = ρ - r := by
            simp only [dist_eq_norm, circleMap, add_sub_add_left_eq_sub, ← sub_mul, norm_mul,
              Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_eq_abs, abs_sub_comm, abs_of_pos (sub_pos.mpr hr_lt)]
          rw [this]
          exact hρ_sub_r.trans_le (min_le_left _ _)
        have hv_le : |v (circleMap c r θ)| ≤ δv := by
          have h1 := hδ_uc _ hz_r _ hz_ρ hdist_z
          have hvp : v (circleMap c ρ θ) = 0 := hv_zero (circleMap c ρ θ) (by
            simp [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ])
          rw [hvp, Real.dist_eq, sub_zero] at h1
          exact h1.le
        have hdu_le : |fderiv ℝ u (circleMap c r θ) (Complex.exp (θ * I))| ≤ max Bu 0 :=
          (hBu r ⟨hr_gt_s₀, hr_lt⟩ θ).trans (le_max_left _ _)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr_pos]
        exact mul_le_mul (mul_le_mul hv_le hdu_le (abs_nonneg _) hδv.le) hr_lt.le hr_pos.le (by positivity)
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hle
    calc |∫ θ in (0 : ℝ)..(2 * Real.pi),
            v (circleMap c r θ) * fderiv ℝ u (circleMap c r θ) (Complex.exp (θ * I)) * r|
        ≤ δv * max Bu 0 * ρ * (2 * Real.pi) := by simpa [Real.norm_eq_abs] using hle
      _ < ε := by
          dsimp only [δv]
          have : 0 < 2 * Real.pi * ρ * (max Bu 0 + 1) := by positivity
          rw [show ε / (2 * Real.pi * ρ * (max Bu 0 + 1)) * max Bu 0 * ρ * (2 * Real.pi) =
            ε * (max Bu 0 / (max Bu 0 + 1)) by field_simp [this.ne']]
          have hlt1 : max Bu 0 / (max Bu 0 + 1) < 1 := by
            rw [div_lt_one (by linarith)]; linarith
          nlinarith
  have hlim_int : Tendsto (fun r : ℝ ↦ ∫ z in ball c r,
      (fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I + v z * Δ u z))
      (𝓝[<] ρ) (𝓝 (∫ z in ball c ρ,
        (fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I + v z * Δ u z))) := by
    have hint_all : IntegrableOn
        (fun z ↦ fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I + v z * Δ u z)
        (ball c ρ) := by
      refine Integrable.add ?_ ?_
      · refine (hu_grad_int.add hv_grad_int).mono' ?_ ?_
        · exact (((ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp_aestronglyMeasurable
            (measurable_fderiv ℝ u).aestronglyMeasurable).mul
            ((ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp_aestronglyMeasurable
            (measurable_fderiv ℝ v).aestronglyMeasurable)).add
            (((ContinuousLinearMap.apply ℝ ℝ I).continuous.comp_aestronglyMeasurable
            (measurable_fderiv ℝ u).aestronglyMeasurable).mul
            ((ContinuousLinearMap.apply ℝ ℝ I).continuous.comp_aestronglyMeasurable
            (measurable_fderiv ℝ v).aestronglyMeasurable))
        · refine ae_of_all _ fun z ↦ ?_
          have h1 : |fderiv ℝ u z 1| ≤ ‖fderiv ℝ u z‖ := by simpa using (fderiv ℝ u z).le_opNorm 1
          have h2 : |fderiv ℝ v z 1| ≤ ‖fderiv ℝ v z‖ := by simpa using (fderiv ℝ v z).le_opNorm 1
          have h3 : |fderiv ℝ u z I| ≤ ‖fderiv ℝ u z‖ := by simpa using (fderiv ℝ u z).le_opNorm I
          have h4 : |fderiv ℝ v z I| ≤ ‖fderiv ℝ v z‖ := by simpa using (fderiv ℝ v z).le_opNorm I
          rw [Real.norm_eq_abs]
          calc |fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I|
              ≤ ‖fderiv ℝ u z‖ * ‖fderiv ℝ v z‖ + ‖fderiv ℝ u z‖ * ‖fderiv ℝ v z‖ :=
                (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; gcongr)
            _ ≤ ‖fderiv ℝ u z‖ ^ 2 + ‖fderiv ℝ v z‖ ^ 2 := by
                nlinarith [sq_nonneg (‖fderiv ℝ u z‖ - ‖fderiv ℝ v z‖)]
      · refine (hu_lap_int.const_mul Mv).mono' ?_ ?_
        · exact (hv_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball |>.mul
            hΔ_meas
        · refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hMv z (ball_subset_closedBall hz)) (norm_nonneg _)
    simp_rw [← integral_indicator measurableSet_ball]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ (ball c ρ).indicator
        (fun z ↦ ‖fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I + v z * Δ u z‖) z)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hρ) fun r hr ↦
        (integrable_indicator_iff measurableSet_ball).mpr (hint_all.mono_set
          (ball_subset_ball hr.2.le)) |>.aestronglyMeasurable)
      ?_ ((integrable_indicator_iff measurableSet_ball).mpr hint_all.norm) ?_
    · filter_upwards [Ioo_mem_nhdsLT hρ] with r hr
      refine ae_of_all _ fun z ↦ ?_
      by_cases hzr : z ∈ ball c r
      · rw [indicator_of_mem hzr, indicator_of_mem (ball_subset_ball hr.2.le hzr)]
      · rw [indicator_of_notMem hzr, norm_zero]; exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) z
    · refine ae_of_all _ fun z ↦ ?_
      by_cases hzp : z ∈ ball c ρ
      · rw [indicator_of_mem hzp]
        refine tendsto_const_nhds.congr' ?_
        have hlt : dist z c < ρ := mem_ball.mp hzp
        filter_upwards [Ioo_mem_nhdsLT hlt] with r hr
        rw [indicator_of_mem (mem_ball.mpr hr.1)]
      · rw [indicator_of_notMem hzp]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hρ] with r hr
        rw [indicator_of_notMem fun h ↦ hzp (ball_subset_ball hr.2.le h)]
  have hzero : ∫ z in ball c ρ,
      (fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I + v z * Δ u z) = 0 := by
    have h0_mem : ∃ δ₀ > 0, δ₀ ≤ ρ / 2 ∧ ∀ r ∈ Ioo (ρ - δ₀) ρ, (0 : ℂ) ∉ sphere c r := by
      have hne : ρ ≠ ‖c‖ := fun h ↦ h0_not_sph (by simpa [mem_sphere, dist_eq_norm, eq_comm] using h)
      refine ⟨if ρ < ‖c‖ then ρ / 2 else min (ρ / 2) ((ρ - ‖c‖) / 2), ?_, ?_, fun r hr ↦ ?_⟩
      · split_ifs with hlt
        · exact half_pos hρ
        · exact lt_min (half_pos hρ) (by linarith [lt_of_le_of_ne (not_lt.mp hlt) hne.symm])
      · split_ifs
        · exact le_rfl
        · exact min_le_left _ _
      · intro hmem
        have hr_eq : r = ‖c‖ := by simpa [mem_sphere, dist_eq_norm, eq_comm] using hmem
        split_ifs at hr with hlt
        · linarith [hr.2]
        · linarith [hr.1, min_le_right (ρ / 2) ((ρ - ‖c‖) / 2)]
    obtain ⟨δ₀, hδ₀, hδ₀_le, havoid⟩ := h0_mem
    refine tendsto_nhds_unique hlim_int (hbd_zero.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (show ρ - δ₀ < ρ by linarith)] with r hr
    have hr1 : r ∈ Ioo (ρ / 2) ρ := ⟨by linarith [hr.1, hδ₀_le], hr.2⟩
    exact (hball_r r hr1 (havoid r hr)).symm
  have hint_g : IntegrableOn
      (fun z ↦ fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I) (ball c ρ) := by
    refine (hu_grad_int.add hv_grad_int).mono' ?_ ?_
    · exact (((ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp_aestronglyMeasurable
        (measurable_fderiv ℝ u).aestronglyMeasurable).mul
        ((ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp_aestronglyMeasurable
        (measurable_fderiv ℝ v).aestronglyMeasurable)).add
        (((ContinuousLinearMap.apply ℝ ℝ I).continuous.comp_aestronglyMeasurable
        (measurable_fderiv ℝ u).aestronglyMeasurable).mul
        ((ContinuousLinearMap.apply ℝ ℝ I).continuous.comp_aestronglyMeasurable
        (measurable_fderiv ℝ v).aestronglyMeasurable))
    · refine ae_of_all _ fun z ↦ ?_
      have h1 : |fderiv ℝ u z 1| ≤ ‖fderiv ℝ u z‖ := by simpa using (fderiv ℝ u z).le_opNorm 1
      have h2 : |fderiv ℝ v z 1| ≤ ‖fderiv ℝ v z‖ := by simpa using (fderiv ℝ v z).le_opNorm 1
      have h3 : |fderiv ℝ u z I| ≤ ‖fderiv ℝ u z‖ := by simpa using (fderiv ℝ u z).le_opNorm I
      have h4 : |fderiv ℝ v z I| ≤ ‖fderiv ℝ v z‖ := by simpa using (fderiv ℝ v z).le_opNorm I
      rw [Real.norm_eq_abs]
      calc |fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I|
          ≤ ‖fderiv ℝ u z‖ * ‖fderiv ℝ v z‖ + ‖fderiv ℝ u z‖ * ‖fderiv ℝ v z‖ :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; gcongr)
        _ ≤ ‖fderiv ℝ u z‖ ^ 2 + ‖fderiv ℝ v z‖ ^ 2 := by
            nlinarith [sq_nonneg (‖fderiv ℝ u z‖ - ‖fderiv ℝ v z‖)]
  have hint_l : IntegrableOn (fun z ↦ v z * Δ u z) (ball c ρ) := by
    refine (hu_lap_int.const_mul Mv).mono' ?_ ?_
    · exact (hv_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball |>.mul
        hΔ_meas
    · refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hMv z (ball_subset_closedBall hz)) (norm_nonneg _)
  rw [integral_add hint_g hint_l] at hzero
  linarith

end EnergyDecay

/-! ## Section 5b: Radial Morrey decay -/

section RadialMorrey

private theorem integral_ball_eq_radial_and_integrableOn {f : ℂ → ℝ} {c : ℂ} {ρ₀ : ℝ}
    (_hρ₀ : 0 < ρ₀) (_hnn : ∀ z, 0 ≤ f z) (hint : IntegrableOn f (ball c ρ₀)) :
    let s : ℝ → ℝ := fun r ↦ r * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap c r θ)
    IntegrableOn s (Ioc 0 ρ₀) ∧
      ∀ r ∈ Ioc 0 ρ₀, ∫ z in ball c r, f z = ∫ t in Ioc 0 r, s t := by
  intro s
  let g : ℝ × ℝ → ℝ := fun p ↦ p.1 * f (c + Complex.polarCoord.symm p)
  have hpre_ball (r : ℝ) : (fun w : ℂ ↦ c + w) ⁻¹' ball c r = ball (0 : ℂ) r := by
    ext w; simp [mem_ball, dist_eq_norm]
  have htrans : IntegrableOn (fun w ↦ f (c + w)) (ball (0 : ℂ) ρ₀) := by
    have hmp : MeasurePreserving (fun w : ℂ ↦ c + w) volume volume := measurePreserving_add_left volume c
    have := (hmp.integrableOn_comp_preimage (Homeomorph.addLeft c).measurableEmbedding).mpr hint
    rwa [hpre_ball] at this
  have hpc_meas : Measurable (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    have : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
        fun p ↦ (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) := by
      funext p
      rw [Complex.polarCoord_symm_apply]
    rw [this]
    exact (Complex.continuous_ofReal.comp continuous_fst).measurable.mul
      ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).measurable.add
        ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).measurable.mul
          measurable_const))
  have hqmp : QuasiMeasurePreserving Complex.polarCoord.symm
      (volume.restrict polarCoord.target) volume := by
    refine ⟨hpc_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
    rw [Measure.map_apply hpc_meas hs, Measure.restrict_apply (hs.preimage hpc_meas)]
    have hlin := Complex.lintegral_comp_polarCoord_symm (s.indicator (fun _ : ℂ ↦ (1 : ℝ≥0∞)))
    have hzero : ∫⁻ w : ℂ, s.indicator (fun _ : ℂ ↦ (1 : ℝ≥0∞)) w = 0 := by
      rw [lintegral_indicator hs, setLIntegral_one, h0]
    rw [hzero] at hlin
    have hfm : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal p.1 * s.indicator (fun _ : ℂ ↦ (1 : ℝ≥0∞)) (Complex.polarCoord.symm p)) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul
        ((measurable_const.indicator hs).comp hpc_meas)
    have hae : ∀ᵐ p ∂volume.restrict polarCoord.target,
        ENNReal.ofReal p.1 * s.indicator (fun _ : ℂ ↦ (1 : ℝ≥0∞)) (Complex.polarCoord.symm p) = 0 :=
      (lintegral_eq_zero_iff hfm).mp hlin
    have hsub_ae : ∀ᵐ p ∂volume.restrict polarCoord.target,
        p ∉ Complex.polarCoord.symm ⁻¹' s := by
      filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet, hae] with p hp hpe hmem
      have hpos : ENNReal.ofReal p.1 ≠ 0 := (ENNReal.ofReal_pos.mpr hp.1).ne'
      change Complex.polarCoord.symm p ∈ s at hmem
      rw [indicator_of_mem hmem, mul_one] at hpe
      exact hpos hpe
    have hmem_zero := ae_iff.mp hsub_ae
    have heq_set : {p : ℝ × ℝ | ¬p ∉ Complex.polarCoord.symm ⁻¹' s} = Complex.polarCoord.symm ⁻¹' s := by
      ext p; simp
    rw [heq_set] at hmem_zero
    rwa [Measure.restrict_apply (hs.preimage hpc_meas)] at hmem_zero
  have hpolar_int : IntegrableOn g (Ioo 0 ρ₀ ×ˢ Ioo (-Real.pi) Real.pi) := by
    have hind : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • (ball (0 : ℂ) ρ₀).indicator (fun w ↦ f (c + w))
        (Complex.polarCoord.symm p)) polarCoord.target := by
      have h1 : Integrable (fun w : ℂ ↦ (ball (0 : ℂ) ρ₀).indicator (fun w ↦ f (c + w)) w) :=
        (integrable_indicator_iff measurableSet_ball).mpr htrans
      refine ⟨?_, ?_⟩
      · exact continuous_fst.aestronglyMeasurable.smul (h1.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
      · have hlin := Complex.lintegral_comp_polarCoord_symm
          (fun w : ℂ ↦ ‖(ball (0 : ℂ) ρ₀).indicator (fun w ↦ f (c + w)) w‖ₑ)
        have hfin : ∫⁻ w : ℂ, ‖(ball (0 : ℂ) ρ₀).indicator (fun w ↦ f (c + w)) w‖ₑ < (∞ : ℝ≥0∞) := h1.2
        change ∫⁻ a : ℝ × ℝ in polarCoord.target,
          ‖a.1 • (ball (0 : ℂ) ρ₀).indicator (fun w ↦ f (c + w)) (Complex.polarCoord.symm a)‖ₑ < (∞ : ℝ≥0∞)
        calc ∫⁻ a : ℝ × ℝ in polarCoord.target,
              ‖a.1 • (ball (0 : ℂ) ρ₀).indicator (fun w ↦ f (c + w)) (Complex.polarCoord.symm a)‖ₑ
            = ∫⁻ p : ℝ × ℝ in polarCoord.target,
                ENNReal.ofReal p.1 • ‖(ball (0 : ℂ) ρ₀).indicator (fun w ↦ f (c + w)) (Complex.polarCoord.symm p)‖ₑ := by
              refine lintegral_congr_ae (ae_restrict_of_forall_mem polarCoord.open_target.measurableSet fun p hp ↦ ?_)
              dsimp only
              rw [eNorm_smul, Real.eNorm_eq_ofReal hp.1.le, smul_eq_mul]
          _ = ∫⁻ w : ℂ, ‖(ball (0 : ℂ) ρ₀).indicator (fun w ↦ f (c + w)) w‖ₑ := hlin
          _ < (∞ : ℝ≥0∞) := hfin
    have hsub : Ioo 0 ρ₀ ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      exact ⟨hr.1, hθ⟩
    refine (hind.mono_set hsub).congr_fun (fun p hp ↦ ?_) (measurableSet_Ioo.prod measurableSet_Ioo)
    have hmem : Complex.polarCoord.symm p ∈ ball (0 : ℂ) ρ₀ := by
      rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
      exact hp.1.2
    dsimp only [g]
    rw [indicator_of_mem hmem, smul_eq_mul]
  have hs_eq_theta (r : ℝ) :
      s r = ∫ θ in Ioo (-Real.pi) Real.pi, g (r, θ) := by
    dsimp only [s, g]
    have : (fun θ : ℝ ↦ r * f (c + Complex.polarCoord.symm (r, θ))) =
        fun θ : ℝ ↦ r * f (circleMap c r θ) := by
      ext θ; rw [TauCeti.add_polarCoord_symm_eq_circleMap]
    rw [this, integral_const_mul]
    congr 1
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hper : Function.Periodic (fun θ : ℝ ↦ f (circleMap c r θ)) (2 * Real.pi) :=
      fun θ ↦ by simp [periodic_circleMap c r θ]
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      (hper.intervalIntegral_add_eq (-Real.pi) 0).symm
  have hs_int_Ioo : IntegrableOn s (Ioo 0 ρ₀) := by
    have hp' : Integrable g ((volume.restrict (Ioo 0 ρ₀)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have h1 := hp'.integral_prod_left
    exact (Integrable.congr h1 (Eventually.of_forall fun r ↦ (hs_eq_theta r).symm))
  have hs_int : IntegrableOn s (Ioc 0 ρ₀) :=
    hs_int_Ioo.congr_set_ae Ioo_ae_eq_Ioc.symm
  refine ⟨hs_int, fun r hr ↦ ?_⟩
  have hsub_r : Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi ⊆ Ioo 0 ρ₀ ×ˢ Ioo (-Real.pi) Real.pi :=
    prod_mono (Ioo_subset_Ioo_right hr.2) Subset.rfl
  have hprod_r : ∫ t in Ioo 0 r, s t =
      ∫ p in Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi, g p := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (hpolar_int.mono_set hsub_r)]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ hs_eq_theta t
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, hprod_r]
  have hind_r := Complex.integral_comp_polarCoord_symm
    (fun w : ℂ ↦ (ball (0 : ℂ) r).indicator (fun w ↦ f (c + w)) w)
  have hset_eq : (∫ w : ℂ, (ball (0 : ℂ) r).indicator (fun w ↦ f (c + w)) w) =
      ∫ z in ball c r, f z := by
    rw [integral_indicator measurableSet_ball]
    have hmp : MeasurePreserving (fun w : ℂ ↦ c + w) volume volume := measurePreserving_add_left volume c
    have := hmp.setIntegral_preimage_emb (Homeomorph.addLeft c).measurableEmbedding f (ball c r)
    rwa [hpre_ball] at this
  rw [← hset_eq, ← hind_r]
  have hzero_out : ∫ p in polarCoord.target,
      p.1 • (ball (0 : ℂ) r).indicator (fun w ↦ f (c + w)) (Complex.polarCoord.symm p) =
      ∫ p in Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi, g p := by
    have hsub_t : Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
      rintro ⟨t, θ⟩ ⟨ht, hθ⟩; exact ⟨ht.1, hθ⟩
    rw [← integral_indicator polarCoord.open_target.measurableSet,
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1; funext ⟨t, θ⟩
    by_cases ht : (t, θ) ∈ polarCoord.target
    · rw [indicator_of_mem ht]
      by_cases htr : t < r
      · have hmem_p : (t, θ) ∈ Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨ht.1, htr⟩, ht.2⟩
        have hmem_b : Complex.polarCoord.symm (t, θ) ∈ ball (0 : ℂ) r := by
          rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos ht.1]; exact htr
        rw [indicator_of_mem hmem_p, indicator_of_mem hmem_b]
        simp [g, smul_eq_mul]
      · have hnot_p : (t, θ) ∉ Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ htr h.1.2
        have hnot_b : Complex.polarCoord.symm (t, θ) ∉ ball (0 : ℂ) r := by
          rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos ht.1]; exact htr
        rw [indicator_of_notMem hnot_p, indicator_of_notMem hnot_b, smul_zero]
    · have hnot_p : (t, θ) ∉ Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ ht (hsub_t h)
      rw [indicator_of_notMem ht, indicator_of_notMem hnot_p]
  exact hzero_out

/-- Elementary Fubini proof of Morrey decay: if `s ≥ 0` is integrable on `(0, ρ₀]` and satisfies
`(7 / 4) * ∫_0^r s ≤ r * s r` a.e. on `(0, ρ₀)`, then for every `ρ ∈ (0, ρ₀]`,
`∫_0^ρ s ≤ ((∫_0^{ρ₀} s) / ρ₀ ^ (7 / 4)) * ρ ^ (7 / 4)`. -/
private theorem morrey_decay_of_radial_ineq {s : ℝ → ℝ} {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hnn : ∀ r ∈ Ioc 0 ρ₀, 0 ≤ s r) (hs_int : IntegrableOn s (Ioc 0 ρ₀))
    (hineq : ∀ᵐ r ∂volume.restrict (Ioo 0 ρ₀),
      (7 / 4 : ℝ) * (∫ t in Ioc 0 r, s t) ≤ r * s r)
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 ρ₀) :
    ∫ t in Ioc 0 ρ, s t ≤
      ((∫ t in Ioc 0 ρ₀, s t) / ρ₀ ^ (7 / 4 : ℝ)) * ρ ^ (7 / 4 : ℝ) := by
  by_cases heq : ρ = ρ₀
  · subst heq
    have hp : 0 < ρ ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hρ.1 _
    rw [div_mul_cancel₀ _ hp.ne']
  have hlt : ρ < ρ₀ := lt_of_le_of_ne hρ.2 heq
  let w : ℝ → ℝ := fun r ↦ (7 / 4 : ℝ) * r ^ (-(11 / 4 : ℝ))
  have hw_cont : ContinuousOn w (Icc ρ ρ₀) :=
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun r hr ↦
      Or.inl (hρ.1.trans_le hr.1).ne')
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  have hw_int (a : ℝ) (ha : ρ ≤ a) (ha₀ : a ≤ ρ₀) :
      ∫ r in Ioc a ρ₀, w r = a ^ (-(7 / 4 : ℝ)) - ρ₀ ^ (-(7 / 4 : ℝ)) := by
    rw [← intervalIntegral.integral_of_le ha₀]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ ↦ -r ^ (-(7 / 4 : ℝ)))
      (f' := w)
      (a := a) (b := ρ₀)
      (fun r hr ↦ by
        rw [uIcc_of_le ha₀] at hr
        have hr_pos : 0 < r := (hρ.1.trans_le ha).trans_le hr.1
        have hd := (Real.hasDerivAt_rpow_const (x := r) (p := -(7 / 4 : ℝ))
          (Or.inl hr_pos.ne')).neg
        convert hd using 1
        dsimp only [w]
        norm_num)
      ((hw_cont.mono (Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc ha₀)
    linarith
  have hD_int_w : IntegrableOn (fun r ↦ w r * ∫ t in Ioc 0 r, s t) (Ioc ρ ρ₀) := by
    have hD_le (r : ℝ) (hr : r ∈ Ioc ρ ρ₀) : ‖∫ t in Ioc 0 r, s t‖ ≤ ∫ t in Ioc 0 ρ₀, s t := by
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun t ht ↦ hnn t ⟨ht.1, ht.2.trans hr.2⟩)]
      exact setIntegral_mono_set hs_int (ae_restrict_of_forall_mem measurableSet_Ioc hnn)
        (Eventually.of_forall fun t ht ↦ ⟨ht.1, ht.2.trans hr.2⟩)
    have hD_meas : AEStronglyMeasurable (fun r ↦ ∫ t in Ioc 0 r, s t) (volume.restrict (Ioc ρ ρ₀)) := by
      have hprim : ContinuousOn (fun r ↦ ∫ t in (0 : ℝ)..r, s t) (Icc 0 ρ₀) := by
        have hint_iv : IntervalIntegrable s volume 0 ρ₀ :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hρ₀.le).mpr hs_int
        have hc := intervalIntegral.continuousOn_primitive_interval' hint_iv (left_mem_uIcc)
        simpa [uIcc_of_le hρ₀.le] using hc
      exact (hprim.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc hρ.1.le le_rfl))).congr
        (fun r hr ↦ by rw [intervalIntegral.integral_of_le (hρ.1.trans hr.1).le])
        |>.aestronglyMeasurable measurableSet_Ioc
    refine (integrableOn_const (C := max Mw 0 * ∫ t in Ioc 0 ρ₀, s t) (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      (((hw_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul hD_meas)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul ((hMw r (Ioc_subset_Icc_self hr)).trans (le_max_left _ _))
      (hD_le r hr) (norm_nonneg _) (le_max_right _ _)
  have hS_int_r : IntegrableOn (fun r ↦ r ^ (-(7 / 4 : ℝ)) * s r) (Ioc ρ ρ₀) := by
    have hpow_c : ContinuousOn (fun r : ℝ ↦ r ^ (-(7 / 4 : ℝ))) (Ioc ρ ρ₀) :=
      ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (hρ.1.trans hr.1).ne'
    refine ((hs_int.mono_set (Ioc_subset_Ioc_left hρ.1.le)).const_mul (ρ ^ (-(7 / 4 : ℝ)))).mono'
      ((hpow_c.aestronglyMeasurable measurableSet_Ioc).mul (hs_int.mono_set (Ioc_subset_Ioc_left hρ.1.le)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_)
    have hrp : 0 < r := hρ.1.trans hr.1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hrp.le _) (hnn r ⟨hrp, hr.2⟩))]
    refine mul_le_mul_of_nonneg_right ?_ (hnn r ⟨hrp, hr.2⟩)
    exact Real.rpow_le_rpow_of_nonpos hρ.1 hr.1.le (by norm_num)
  have hle_int : ∫ r in Ioc ρ ρ₀, w r * (∫ t in Ioc 0 r, s t) ≤
      ∫ r in Ioc ρ ρ₀, r ^ (-(7 / 4 : ℝ)) * s r := by
    refine setIntegral_mono_ae_restrict hD_int_w hS_int_r ?_
    have hae_sub : ∀ᵐ r ∂volume.restrict (Ioc ρ ρ₀),
        (7 / 4 : ℝ) * (∫ t in Ioc 0 r, s t) ≤ r * s r := by
      have h1 : volume.restrict (Ioc ρ ρ₀) = volume.restrict (Ioo ρ ρ₀) :=
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
      rw [h1]
      exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hρ.1.le) hineq
    filter_upwards [hae_sub, ae_restrict_mem measurableSet_Ioc] with r hri hr
    have hrp : 0 < r := hρ.1.trans hr.1
    have hmul := mul_le_mul_of_nonneg_left hri (Real.rpow_nonneg hrp.le (-(11 / 4 : ℝ)))
    have hr_pow : r ^ (-(11 / 4 : ℝ)) * r = r ^ (-(7 / 4 : ℝ)) := by
      have h := (Real.rpow_add hrp (-(11 / 4 : ℝ)) 1).symm
      rw [Real.rpow_one] at h
      rw [h]; norm_num
    calc w r * (∫ t in Ioc 0 r, s t)
        = r ^ (-(11 / 4 : ℝ)) * ((7 / 4 : ℝ) * ∫ t in Ioc 0 r, s t) := by dsimp only [w]; ring
      _ ≤ r ^ (-(11 / 4 : ℝ)) * (r * s r) := hmul
      _ = r ^ (-(7 / 4 : ℝ)) * s r := by rw [← mul_assoc, hr_pow]
  -- Evaluate LHS by Fubini on `Ioc ρ ρ₀ × Ioc 0 ρ₀`.
  have hfubini : ∫ r in Ioc ρ ρ₀, w r * (∫ t in Ioc 0 r, s t) =
      ρ ^ (-(7 / 4 : ℝ)) * (∫ t in Ioc 0 ρ, s t) -
      ρ₀ ^ (-(7 / 4 : ℝ)) * (∫ t in Ioc 0 ρ₀, s t) +
      ∫ t in Ioc ρ ρ₀, t ^ (-(7 / 4 : ℝ)) * s t := by
    let F_rt : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ w p.1 * s p.2)
    have hF_int : Integrable F_rt ((volume.restrict (Ioc ρ ρ₀)).prod (volume.restrict (Ioc 0 ρ₀))) := by
      have hw_int_ioc : Integrable w (volume.restrict (Ioc ρ ρ₀)) :=
        (hw_cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hdom : Integrable (fun p : ℝ × ℝ ↦ w p.1 * s p.2)
          ((volume.restrict (Ioc ρ ρ₀)).prod (volume.restrict (Ioc 0 ρ₀))) :=
        hw_int_ioc.mul_prod hs_int
      exact hdom.indicator (measurableSet_le measurable_snd measurable_fst)
    have hleft : ∫ r in Ioc ρ ρ₀, w r * (∫ t in Ioc 0 r, s t) =
        ∫ r in Ioc ρ ρ₀, ∫ t in Ioc 0 ρ₀, F_rt (r, t) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      rw [← integral_const_mul, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioc]
      congr 1; funext t
      by_cases ht : t ∈ Ioc 0 ρ₀
      · rw [indicator_of_mem ht]
        by_cases htr : t ≤ r
        · have : t ∈ Ioc 0 r := ⟨ht.1, htr⟩
          rw [indicator_of_mem this]; simp [F_rt, htr]
        · have : t ∉ Ioc 0 r := fun h ↦ htr h.2
          rw [indicator_of_notMem this]; simp [F_rt, htr]
      · have : t ∉ Ioc 0 r := fun h ↦ ht ⟨h.1, h.2.trans hr.2⟩
        rw [indicator_of_notMem ht, indicator_of_notMem this]
    have hright : ∫ t in Ioc 0 ρ₀, ∫ r in Ioc ρ ρ₀, F_rt (r, t) =
        ρ ^ (-(7 / 4 : ℝ)) * (∫ t in Ioc 0 ρ, s t) -
        ρ₀ ^ (-(7 / 4 : ℝ)) * (∫ t in Ioc 0 ρ₀, s t) +
        ∫ t in Ioc ρ ρ₀, t ^ (-(7 / 4 : ℝ)) * s t := by
      have hinner (t : ℝ) (ht : t ∈ Ioc 0 ρ₀) :
          ∫ r in Ioc ρ ρ₀, F_rt (r, t) =
            ((max ρ t) ^ (-(7 / 4 : ℝ)) - ρ₀ ^ (-(7 / 4 : ℝ))) * s t := by
        have heq_i : (∫ r in Ioc ρ ρ₀, F_rt (r, t)) =
            (∫ r in Ioc (max ρ t) ρ₀, w r) * s t := by
          rw [← integral_mul_const, ← integral_indicator measurableSet_Ioc,
            ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae ?_
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with r hrt
          have hrt' : r ≠ t := by simpa using hrt
          by_cases hr : r ∈ Ioc ρ ρ₀
          · rw [indicator_of_mem hr]
            by_cases htr : t ≤ r
            · have : r ∈ Ioc (max ρ t) ρ₀ := by
                rcases le_or_gt t ρ with hle | hgt
                · rw [max_eq_left hle]; exact hr
                · rw [max_eq_right hgt.le]
                  exact ⟨lt_of_le_of_ne htr hrt'.symm, hr.2⟩
              rw [indicator_of_mem this]; simp [F_rt, htr]
            · have : r ∉ Ioc (max ρ t) ρ₀ := fun h ↦ htr (le_of_lt ((le_max_right ρ t).trans_lt h.1))
              rw [indicator_of_notMem this]; simp [F_rt, htr]
          · have : r ∉ Ioc (max ρ t) ρ₀ := fun h ↦ hr ⟨(le_max_left ρ t).trans_lt h.1, h.2⟩
            rw [indicator_of_notMem hr, indicator_of_notMem this]
        rw [heq_i, hw_int (max ρ t) (le_max_left _ _) (max_le hρ.2 ht.2)]
      rw [setIntegral_congr_fun measurableSet_Ioc hinner]
      have hsplit : (Ioc 0 ρ₀ : Set ℝ) = Ioc 0 ρ ∪ Ioc ρ ρ₀ := (Ioc_union_Ioc_eq_Ioc hρ.1.le hρ.2).symm
      have hdisj : Disjoint (Ioc 0 ρ) (Ioc ρ ρ₀) := Ioc_disjoint_Ioc_of_le le_rfl
      have hm1 : IntegrableOn (fun t ↦ (max ρ t) ^ (-(7 / 4 : ℝ)) * s t) (Ioc 0 ρ₀) := by
        refine ((hs_int.const_mul (ρ ^ (-(7 / 4 : ℝ)))).mono' ?_ ?_)
        · exact ((Continuous.rpow_const (continuous_const.max continuous_id) fun t ↦
              Or.inl (hρ.1.trans_le (le_max_left ρ t)).ne').aestronglyMeasurable).mul
            hs_int.aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hρ.1.trans_le (le_max_left ρ t)).le _)
            (hnn t ht))]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hρ.1 (le_max_left ρ t) (by norm_num)) (hnn t ht)
      have hm2 : IntegrableOn (fun t ↦ ρ₀ ^ (-(7 / 4 : ℝ)) * s t) (Ioc 0 ρ₀) :=
        hs_int.const_mul _
      rw [show (fun t ↦ ((max ρ t) ^ (-(7 / 4 : ℝ)) - ρ₀ ^ (-(7 / 4 : ℝ))) * s t) =
          fun t ↦ (max ρ t) ^ (-(7 / 4 : ℝ)) * s t - ρ₀ ^ (-(7 / 4 : ℝ)) * s t by ext t; ring,
        integral_sub hm1 hm2, integral_const_mul, hsplit,
        setIntegral_union hdisj measurableSet_Ioc
          (hm1.mono_set (Ioc_subset_Ioc_right hρ.2))
          (hm1.mono_set (Ioc_subset_Ioc_left hρ.1.le))]
      have h1_eq : ∫ t in Ioc 0 ρ, (max ρ t) ^ (-(7 / 4 : ℝ)) * s t =
          ρ ^ (-(7 / 4 : ℝ)) * ∫ t in Ioc 0 ρ, s t := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [max_eq_left ht.2]
      have h2_eq : ∫ t in Ioc ρ ρ₀, (max ρ t) ^ (-(7 / 4 : ℝ)) * s t =
          ∫ t in Ioc ρ ρ₀, t ^ (-(7 / 4 : ℝ)) * s t :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [max_eq_right ht.1.le]
      rw [h1_eq, h2_eq]; ring
    rw [hleft, MeasureTheory.integral_integral_swap (f := fun r t ↦ F_rt (r, t)) hF_int, hright]
  rw [hfubini] at hle_int
  have hcancel : ρ ^ (-(7 / 4 : ℝ)) * (∫ t in Ioc 0 ρ, s t) ≤
      ρ₀ ^ (-(7 / 4 : ℝ)) * (∫ t in Ioc 0 ρ₀, s t) := by linarith
  have hρp : 0 < ρ ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hρ.1 _
  have hρ₀p : 0 < ρ₀ ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hρ₀ _
  rw [Real.rpow_neg hρ.1.le, Real.rpow_neg hρ₀.le] at hcancel
  have := mul_le_mul_of_nonneg_left hcancel hρp.le
  rw [← mul_assoc, mul_inv_cancel₀ hρp.ne', one_mul] at this
  calc ∫ t in Ioc 0 ρ, s t
      ≤ ρ ^ (7 / 4 : ℝ) * ((ρ₀ ^ (7 / 4 : ℝ))⁻¹ * ∫ t in Ioc 0 ρ₀, s t) := this
    _ = ((∫ t in Ioc 0 ρ₀, s t) / ρ₀ ^ (7 / 4 : ℝ)) * ρ ^ (7 / 4 : ℝ) := by ring

end RadialMorrey

/-! ## Section 5c: Complex gradient and distributional `∂̄` across a puncture -/

section ComplexGrad

private noncomputable def complexGrad (φ : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ φ z 1 : ℂ) - I * (fderiv ℝ φ z I : ℂ)

private theorem norm_complexGrad_sq (φ : ℂ → ℝ) (z : ℂ) :
    ‖complexGrad φ z‖ ^ 2 = fderiv ℝ φ z 1 ^ 2 + fderiv ℝ φ z I ^ 2 := by
  rw [complexGrad, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero,
    Complex.sub_im, Complex.mul_im]
  ring

private theorem norm_complexGrad_le_norm_fderiv (φ : ℂ → ℝ) (z : ℂ) :
    ‖complexGrad φ z‖ ≤ Real.sqrt 2 * ‖fderiv ℝ φ z‖ := by
  have h1 : fderiv ℝ φ z 1 ^ 2 ≤ ‖fderiv ℝ φ z‖ ^ 2 := by
    have := (fderiv ℝ φ z).le_opNorm 1
    simp only [Real.norm_eq_abs, norm_one, mul_one] at this
    nlinarith [sq_abs (fderiv ℝ φ z 1), abs_nonneg (fderiv ℝ φ z 1)]
  have h2 : fderiv ℝ φ z I ^ 2 ≤ ‖fderiv ℝ φ z‖ ^ 2 := by
    have := (fderiv ℝ φ z).le_opNorm I
    simp only [Real.norm_eq_abs, Complex.norm_I, mul_one] at this
    nlinarith [sq_abs (fderiv ℝ φ z I), abs_nonneg (fderiv ℝ φ z I)]
  have hsq : ‖complexGrad φ z‖ ^ 2 ≤ (Real.sqrt 2 * ‖fderiv ℝ φ z‖) ^ 2 := by
    rw [norm_complexGrad_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  nlinarith [norm_nonneg (complexGrad φ z),
    mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg (fderiv ℝ φ z))]

private theorem conjWirtingerDeriv_complexGrad {φ : ℂ → ℝ} {z : ℂ}
    (hφ : ContDiffAt ℝ 2 φ z) :
    TauCeti.conjWirtingerDeriv (complexGrad φ) z 1 = (2 : ℂ)⁻¹ * (Δ φ z : ℂ) := by
  have hDf : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1_d : DifferentiableAt ℝ (fun w ↦ fderiv ℝ φ w 1) z :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).differentiableAt.comp z hDf
  have hI_d : DifferentiableAt ℝ (fun w ↦ fderiv ℝ φ w I) z :=
    (ContinuousLinearMap.apply ℝ ℝ I).differentiableAt.comp z hDf
  have hsymm : fderiv ℝ (fun w ↦ fderiv ℝ φ w 1) z I =
      fderiv ℝ (fun w ↦ fderiv ℝ φ w I) z 1 := by
    have hL1 : fderiv ℝ (fun w ↦ fderiv ℝ φ w 1) z I = fderiv ℝ (fderiv ℝ φ) z I 1 := by
      have hf := (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt.comp z hDf.hasFDerivAt
      exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L I) hf.fderiv
    have hLI : fderiv ℝ (fun w ↦ fderiv ℝ φ w I) z 1 = fderiv ℝ (fderiv ℝ φ) z 1 I := by
      have hf := (ContinuousLinearMap.apply ℝ ℝ I).hasFDerivAt.comp z hDf.hasFDerivAt
      exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L 1) hf.fderiv
    rw [hL1, hLI]
    exact (hφ.isSymmSndFDerivAt (by norm_num)).eq I 1
  have hcg_fd : HasFDerivAt (complexGrad φ)
      ((Complex.ofRealCLM.comp (fderiv ℝ (fun w ↦ fderiv ℝ φ w 1) z)) -
        (ContinuousLinearMap.mulLeftRight ℝ ℂ I 1).comp
          (Complex.ofRealCLM.comp (fderiv ℝ (fun w ↦ fderiv ℝ φ w I) z))) z := by
    have ha := Complex.ofRealCLM.hasFDerivAt.comp z h1_d.hasFDerivAt
    have hb := (ContinuousLinearMap.mulLeftRight ℝ ℂ I 1).hasFDerivAt.comp z
      (Complex.ofRealCLM.hasFDerivAt.comp z hI_d.hasFDerivAt)
    have hfun : (fun w ↦ (fderiv ℝ φ w 1 : ℂ) - I * (fderiv ℝ φ w I : ℂ) * 1) = complexGrad φ := by
      ext w; simp [complexGrad]
    exact hfun ▸ ha.sub hb
  rw [TauCeti.conjWirtingerDeriv_apply, hcg_fd.fderiv,
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hDf]
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, ContinuousLinearMap.mulLeftRight_apply, mul_one,
    smul_eq_mul, Complex.ofReal_add, hsymm]
  have hI2 : I ^ 2 = (-1 : ℂ) := Complex.I_sq
  linear_combination (2 : ℂ)⁻¹ * (fderiv ℝ (fun w ↦ fderiv ℝ φ w I) z I : ℂ) * (-hI2)

private theorem contDiffOn_complexGrad {φ : ℂ → ℝ} {s : Set ℂ} {n : ℕ∞}
    (hs : IsOpen s) (hφ : ContDiffOn ℝ ((n : ℕ∞ω) + 1) φ s) :
    ContDiffOn ℝ (n : ℕ∞ω) (complexGrad φ) s := by
  have hDf : ContDiffOn ℝ (n : ℕ∞ω) (fderiv ℝ φ) s :=
    hφ.fderiv_of_isOpen hs (by simp)
  have h1 : ContDiffOn ℝ (n : ℕ∞ω) (fun z ↦ (fderiv ℝ φ z 1 : ℂ)) s :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hDf)
  have hI : ContDiffOn ℝ (n : ℕ∞ω) (fun z ↦ I * (fderiv ℝ φ z I : ℂ)) s :=
    contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((ContinuousLinearMap.apply ℝ ℝ I).contDiff.comp_contDiffOn hDf))
  exact h1.sub hI

private theorem hasWeakConjWirtingerDerivOn_complexGrad_of_contDiffOn
    {Ω : Opens ℂ} {φ : ℂ → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) :
    TauCeti.HasWeakConjWirtingerDerivOn volume Ω (complexGrad φ)
      (fun z ↦ (2 : ℂ)⁻¹ * (Δ φ z : ℂ)) := by
  have hcg : ContDiffOn ℝ 1 (complexGrad φ) Ω :=
    contDiffOn_complexGrad (n := 1) Ω.isOpen (hφ.of_le (by norm_num))
  have hw := TauCeti.hasWeakConjWirtingerDerivOn_of_contDiffOn (μ := volume) hcg
  refine hw.congr_ae_deriv (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun z hz ↦ ?_)
  exact conjWirtingerDeriv_complexGrad (hφ.contDiffAt (Ω.isOpen.mem_nhds hz))

/-- If `φ : ℂ → ℝ` is `C²` on `ball 0 r \ {0}`, with `‖∇φ‖² ∈ L¹(ball 0 r)` and
`Δφ ∈ L¹(ball 0 r)`, then `complexGrad φ` satisfies the distributional equation
`∂̄ (complexGrad φ) = (1/2) Δφ` across the puncture `0` on `ball 0 r`. -/
private theorem hasWeakConjWirtingerDerivOn_complexGrad_of_punctured
    {r : ℝ} (hr : 0 < r) {φ : ℂ → ℝ}
    (hφ_smooth : ContDiffOn ℝ 2 φ (ball (0 : ℂ) r \ {0}))
    (hφ_grad : IntegrableOn (fun z ↦ ‖fderiv ℝ φ z‖ ^ 2) (ball (0 : ℂ) r))
    (hφ_lap : IntegrableOn (Δ φ) (ball (0 : ℂ) r)) :
    TauCeti.HasWeakConjWirtingerDerivOn volume ⟨ball (0 : ℂ) r, isOpen_ball⟩
      (complexGrad φ) (fun z ↦ (2 : ℂ)⁻¹ * (Δ φ z : ℂ)) := by
  have hu_loc : LocallyIntegrableOn (complexGrad φ) (ball (0 : ℂ) r) volume := by
    have hu_int : IntegrableOn (complexGrad φ) (ball (0 : ℂ) r) := by
      have hdom : IntegrableOn (fun z ↦ Real.sqrt 2 * (1 + ‖fderiv ℝ φ z‖ ^ 2)) (ball (0 : ℂ) r) :=
        ((integrableOn_const (hs := measure_ball_lt_top.ne)).add hφ_grad).const_mul (Real.sqrt 2)
      refine hdom.mono' ?_ (ae_of_all _ fun z ↦ (norm_complexGrad_le_norm_fderiv φ z).trans ?_)
      · exact (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_aestronglyMeasurable
            (measurable_fderiv ℝ φ).aestronglyMeasurable)).sub
          (aestronglyMeasurable_const.mul (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
            ((ContinuousLinearMap.apply ℝ ℝ I).continuous.comp_aestronglyMeasurable
              (measurable_fderiv ℝ φ).aestronglyMeasurable)))
      · gcongr; nlinarith [sq_nonneg (‖fderiv ℝ φ z‖ - 1)]
    exact hu_int.locallyIntegrableOn
  have hg_int : IntegrableOn (fun z ↦ (2 : ℂ)⁻¹ * (Δ φ z : ℂ)) (ball (0 : ℂ) r) :=
    (Complex.ofRealCLM.integrable_comp hφ_lap).const_mul ((2 : ℂ)⁻¹)
  have hg_loc : LocallyIntegrableOn (fun z ↦ (2 : ℂ)⁻¹ * (Δ φ z : ℂ)) (ball (0 : ℂ) r) volume :=
    hg_int.locallyIntegrableOn
  rw [TauCeti.hasWeakConjWirtingerDerivOn_iff]
  refine ⟨inferInstance, hu_loc, hg_loc, fun ψ ↦ ?_⟩
  let Ωp : Opens ℂ := ⟨ball (0 : ℂ) r \ {0}, (isOpen_ball.inter isClosed_singleton.isOpen_compl)⟩
  have hwp : TauCeti.HasWeakConjWirtingerDerivOn volume Ωp (complexGrad φ)
      (fun z ↦ (2 : ℂ)⁻¹ * (Δ φ z : ℂ)) :=
    hasWeakConjWirtingerDerivOn_complexGrad_of_contDiffOn hφ_smooth
  obtain ⟨Mψ, hMψ⟩ := ψ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    ψ.continuous.continuousOn
  have hψ_le (z : ℂ) : |ψ z| ≤ max Mψ 0 := by
    by_cases hz : z ∈ tsupport (ψ : ℂ → ℝ)
    · have h1 : |ψ z| ≤ Mψ := by simpa [Real.norm_eq_abs] using hMψ z hz
      exact h1.trans (le_max_left _ _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  let ε : ℕ → ℝ := fun n ↦ min (r / 4) (1 / ((n : ℝ) + 4))
  have hε_pos (n : ℕ) : 0 < ε n := lt_min (by linarith) (by positivity)
  have hε_lt (n : ℕ) : ε n < 1 := (min_le_right _ _).trans_lt (by
    rw [div_lt_one (by positivity)]; linarith)
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (hε_pos n).le) (fun n ↦ min_le_right _ _) ?_
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 3)
    refine h.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    push_cast; ring_nf
  let ψn (n : ℕ) : 𝓓(Ωp, ℝ) :=
    { toFun := fun z ↦ logCutoff (ε n) z * ψ z
      contDiff' := (contDiff_logCutoff (hε_pos n) (hε_lt n)).mul ψ.contDiff
      hasCompactSupport' := ψ.hasCompactSupport.mul_left
      tsupport_subset' := fun z hz ↦ by
        have hzψ : z ∈ tsupport (ψ : ℂ → ℝ) :=
          closure_mono (Function.support_mul_subset_right _ _) hz
        refine ⟨ψ.tsupport_subset hzψ, fun h0 ↦ ?_⟩
        subst h0
        have hnot : (0 : ℂ) ∉ tsupport (fun w ↦ logCutoff (ε n) w * ψ w) := by
          rw [notMem_tsupport_iff_eventuallyEq]
          filter_upwards [ball_mem_nhds (0 : ℂ) (hε_pos n)] with w hw
          simp [logCutoff_eq_zero_of_norm_le (hε_pos n) (hε_lt n) (mem_ball_zero_iff.mp hw).le]
        exact hnot hz }
  have hstep (n : ℕ) :
      (∫ z, lineDeriv ℝ (ψn n : ℂ → ℝ) z 1 • complexGrad φ z) +
        I • (∫ z, lineDeriv ℝ (ψn n : ℂ → ℝ) z I • complexGrad φ z) =
      -(2 : ℂ) • ∫ z, (ψn n : ℂ → ℝ) z • ((2 : ℂ)⁻¹ * (Δ φ z : ℂ)) :=
    hwp.integral_lineDeriv_smul_add_I_smul_eq_neg_two_smul_integral_smul (ψn n)
  have hderiv_ψn (n : ℕ) (v : ℂ) (z : ℂ) :
      lineDeriv ℝ (ψn n : ℂ → ℝ) z v =
        logCutoff (ε n) z * lineDeriv ℝ (ψ : ℂ → ℝ) z v +
        fderiv ℝ (logCutoff (ε n)) z v * ψ z := by
    have hd1 : DifferentiableAt ℝ (logCutoff (ε n)) z :=
      (contDiff_logCutoff (hε_pos n) (hε_lt n)).differentiable (by simp) z
    have hd2 : DifferentiableAt ℝ (ψ : ℂ → ℝ) z :=
      ψ.contDiff.differentiable (by simp) z
    have hd12 : DifferentiableAt ℝ (fun w ↦ logCutoff (ε n) w * ψ w) z := hd1.mul hd2
    have hmul : (ψn n : ℂ → ℝ) = fun w ↦ logCutoff (ε n) w * ψ w := rfl
    rw [hmul, hd12.lineDeriv_eq_fderiv, hd2.lineDeriv_eq_fderiv, fderiv_fun_mul hd1 hd2]
    simp [add_apply, smul_apply, smul_eq_mul, mul_comm]
  have hgrad_meas : AEStronglyMeasurable (complexGrad φ) volume :=
    (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_aestronglyMeasurable
        (measurable_fderiv ℝ φ).aestronglyMeasurable)).sub
      (aestronglyMeasurable_const.mul (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
        ((ContinuousLinearMap.apply ℝ ℝ I).continuous.comp_aestronglyMeasurable
          (measurable_fderiv ℝ φ).aestronglyMeasurable)))
  have hgrad_dom_int : IntegrableOn (fun z ↦ ‖complexGrad φ z‖ ^ 2) (ball (0 : ℂ) r) := by
    refine (hφ_grad.const_mul 2).mono' (hgrad_meas.restrict.norm.pow 2) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := norm_complexGrad_le_norm_fderiv φ z
    have hsq : ‖complexGrad φ z‖ ^ 2 ≤ (Real.sqrt 2 * ‖fderiv ℝ φ z‖) ^ 2 := by
      nlinarith [norm_nonneg (complexGrad φ z),
        mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg (fderiv ℝ φ z))]
    rwa [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  have hcutoff_meas (n : ℕ) (v : ℂ) :
      AEStronglyMeasurable (fun z ↦ fderiv ℝ (logCutoff (ε n)) z v * ψ z) volume :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_aestronglyMeasurable
      (measurable_fderiv ℝ (logCutoff (ε n))).aestronglyMeasurable).mul
      ψ.continuous.aestronglyMeasurable
  have hcutoff_term (v : ℂ) :
      Tendsto (fun n ↦ ∫ z, (fderiv ℝ (logCutoff (ε n)) z v * ψ z) • complexGrad φ z)
        atTop (𝓝 0) := by
    have hle_n (n : ℕ) :
        ‖∫ z, (fderiv ℝ (logCutoff (ε n)) z v * ψ z) • complexGrad φ z‖ ≤
          max Mψ 0 * ‖v‖ *
            Real.sqrt (∫ z in ball (0 : ℂ) r, ‖fderiv ℝ (logCutoff (ε n)) z‖ ^ 2) *
            Real.sqrt (∫ z in ball (0 : ℂ) r, ‖complexGrad φ z‖ ^ 2) := by
      have hsupp : Function.support (fun z ↦ (fderiv ℝ (logCutoff (ε n)) z v * ψ z) • complexGrad φ z) ⊆
          ball (0 : ℂ) r := by
        intro z hz
        have hψz : z ∈ tsupport (ψ : ℂ → ℝ) := subset_tsupport _ (by
          intro h0; exact hz (by simp [h0]))
        exact ψ.tsupport_subset hψz
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : ℂ) r)
        (fun z hz ↦ by_contra fun hne ↦ hz (hsupp hne))]
      have hη_sq : IntegrableOn (fun z ↦ ‖fderiv ℝ (logCutoff (ε n)) z‖ ^ 2) (ball (0 : ℂ) r) :=
        (integrableOn_norm_sq_fderiv_logCutoff (hε_pos n) (hε_lt n)).mono_set (subset_univ _)
      have hcs : ∫ z in ball (0 : ℂ) r,
          ‖fderiv ℝ (logCutoff (ε n)) z‖ * ‖complexGrad φ z‖ ≤
          Real.sqrt (∫ z in ball (0 : ℂ) r, ‖fderiv ℝ (logCutoff (ε n)) z‖ ^ 2) *
          Real.sqrt (∫ z in ball (0 : ℂ) r, ‖complexGrad φ z‖ ^ 2) := by
        have h1 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
          Real.HolderConjugate.two_two
          (ae_of_all _ fun z ↦ norm_nonneg (fderiv ℝ (logCutoff (ε n)) z))
          (ae_of_all _ fun z ↦ norm_nonneg (complexGrad φ z))
          (by
            rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
              (measurable_fderiv ℝ (logCutoff (ε n))).aestronglyMeasurable.restrict.norm]
            have h2 := hη_sq.2
            simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), one_div]
            exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by
              have heq : (∫⁻ z in ball (0 : ℂ) r, ‖‖fderiv ℝ (logCutoff (ε n)) z‖‖ₑ ^ (2 : ℝ)) =
                  ∫⁻ z in ball (0 : ℂ) r, ‖‖fderiv ℝ (logCutoff (ε n)) z‖ ^ 2‖ₑ := by
                refine lintegral_congr fun z ↦ ?_
                rw [Real.eNorm_eq_ofReal (norm_nonneg _), Real.eNorm_eq_ofReal (sq_nonneg _),
                  ENNReal.ofReal_pow (norm_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                  ENNReal.rpow_natCast]
              rw [heq]; exact h2.ne))
          (by
            rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
              hgrad_meas.restrict.norm]
            have h2 := hgrad_dom_int.2
            simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), one_div]
            exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by
              have heq : (∫⁻ z in ball (0 : ℂ) r, ‖‖complexGrad φ z‖‖ₑ ^ (2 : ℝ)) =
                  ∫⁻ z in ball (0 : ℂ) r, ‖‖complexGrad φ z‖ ^ 2‖ₑ := by
                refine lintegral_congr fun z ↦ ?_
                rw [Real.eNorm_eq_ofReal (norm_nonneg _), Real.eNorm_eq_ofReal (sq_nonneg _),
                  ENNReal.ofReal_pow (norm_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                  ENNReal.rpow_natCast]
              rw [heq]; exact h2.ne))
        simpa [Real.rpow_two, ← Real.sqrt_eq_rpow, ← one_div] using h1
      have hdom_ball := (hη_sq.add hgrad_dom_int).const_mul (max Mψ 0 * ‖v‖)
      have hnorm_bound (z : ℂ) :
          ‖(fderiv ℝ (logCutoff (ε n)) z v * ψ z) • complexGrad φ z‖ ≤
            (max Mψ 0 * ‖v‖) * (‖fderiv ℝ (logCutoff (ε n)) z‖ * ‖complexGrad φ z‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have hv : |fderiv ℝ (logCutoff (ε n)) z v| ≤ ‖fderiv ℝ (logCutoff (ε n)) z‖ * ‖v‖ := by
          simpa [Real.norm_eq_abs] using (fderiv ℝ (logCutoff (ε n)) z).le_opNorm v
        have hψz : |ψ z| ≤ max Mψ 0 := hψ_le z
        have hM_nn : 0 ≤ max Mψ 0 := le_max_right _ _
        calc |fderiv ℝ (logCutoff (ε n)) z v| * |ψ z| * ‖complexGrad φ z‖
            ≤ (‖fderiv ℝ (logCutoff (ε n)) z‖ * ‖v‖) * max Mψ 0 * ‖complexGrad φ z‖ := by
              gcongr
          _ = (max Mψ 0 * ‖v‖) * (‖fderiv ℝ (logCutoff (ε n)) z‖ * ‖complexGrad φ z‖) := by ring
      have hprod_le (z : ℂ) :
          (max Mψ 0 * ‖v‖) * (‖fderiv ℝ (logCutoff (ε n)) z‖ * ‖complexGrad φ z‖) ≤
            (max Mψ 0 * ‖v‖) * (‖fderiv ℝ (logCutoff (ε n)) z‖ ^ 2 + ‖complexGrad φ z‖ ^ 2) := by
        have hM_nn : 0 ≤ max Mψ 0 := le_max_right _ _
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM_nn (norm_nonneg v))
        nlinarith [sq_nonneg (‖fderiv ℝ (logCutoff (ε n)) z‖ - ‖complexGrad φ z‖)]
      calc ‖∫ z in ball (0 : ℂ) r, (fderiv ℝ (logCutoff (ε n)) z v * ψ z) • complexGrad φ z‖
          ≤ ∫ z in ball (0 : ℂ) r, ‖(fderiv ℝ (logCutoff (ε n)) z v * ψ z) • complexGrad φ z‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ z in ball (0 : ℂ) r,
              (max Mψ 0 * ‖v‖) * (‖fderiv ℝ (logCutoff (ε n)) z‖ * ‖complexGrad φ z‖) := by
            refine setIntegral_mono_on ?_ ?_ measurableSet_ball fun z _ ↦ hnorm_bound z
            · exact hdom_ball.mono' ((hcutoff_meas n v).restrict.smul hgrad_meas.restrict).norm
                (ae_of_all _ fun z ↦ by
                  rw [Real.norm_of_nonneg (norm_nonneg _)]
                  exact (hnorm_bound z).trans (hprod_le z))
            · exact hdom_ball.mono'
                (aestronglyMeasurable_const.mul
                  ((measurable_fderiv ℝ _).aestronglyMeasurable.norm.mul hgrad_meas.restrict.norm))
                (ae_of_all _ fun z ↦ by
                  rw [Real.norm_of_nonneg (by positivity)]
                  exact hprod_le z)
        _ = (max Mψ 0 * ‖v‖) * ∫ z in ball (0 : ℂ) r,
              ‖fderiv ℝ (logCutoff (ε n)) z‖ * ‖complexGrad φ z‖ := integral_const_mul _ _
        _ ≤ (max Mψ 0 * ‖v‖) * (Real.sqrt (∫ z in ball (0 : ℂ) r, ‖fderiv ℝ (logCutoff (ε n)) z‖ ^ 2) *
              Real.sqrt (∫ z in ball (0 : ℂ) r, ‖complexGrad φ z‖ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left hcs (mul_nonneg (le_max_right _ _) (norm_nonneg v))
        _ = _ := by ring
    refine squeeze_zero_norm hle_n ?_
    have hε_gt : Tendsto ε atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ε hε_tend (Eventually.of_forall hε_pos)
    have hη_t : Tendsto (fun n ↦ ∫ z in ball (0 : ℂ) r, ‖fderiv ℝ (logCutoff (ε n)) z‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ integral_nonneg fun z ↦ sq_nonneg _)
        (fun n ↦ by
          calc ∫ z in ball (0 : ℂ) r, ‖fderiv ℝ (logCutoff (ε n)) z‖ ^ 2
              ≤ ∫ z in univ, ‖fderiv ℝ (logCutoff (ε n)) z‖ ^ 2 :=
                setIntegral_mono_set (integrableOn_norm_sq_fderiv_logCutoff (hε_pos n) (hε_lt n))
                  (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ _ ↦ mem_univ _)
            _ = ∫ z : ℂ, ‖fderiv ℝ (logCutoff (ε n)) z‖ ^ 2 := setIntegral_univ)
        (tendsto_integral_norm_sq_fderiv_logCutoff.comp hε_gt)
    have := ((hη_t.sqrt.const_mul (max Mψ 0 * ‖v‖)).mul_const
      (Real.sqrt (∫ z in ball (0 : ℂ) r, ‖complexGrad φ z‖ ^ 2)))
    simpa using this
  have hlog_ae_one : ∀ᵐ z : ℂ, Tendsto (fun n ↦ logCutoff (ε n) z) atTop (𝓝 1) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with z hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (by simpa using hz)
    refine tendsto_const_nhds.congr' ?_
    have hsqrt_t : Tendsto (fun n ↦ Real.sqrt (ε n)) atTop (𝓝 0) := by
      simpa using hε_tend.sqrt
    filter_upwards [hsqrt_t.eventually (gt_mem_nhds hz_pos)] with n hn
    exact (logCutoff_eq_one_of_sqrt_le_norm (hε_pos n) (hε_lt n) hn.le).symm
  let hψv_test (v : ℂ) : 𝓓(⟨ball (0 : ℂ) r, isOpen_ball⟩, ℝ) :=
    { toFun := fun z ↦ lineDeriv ℝ (ψ : ℂ → ℝ) z v
      contDiff' := by
        have : (fun z ↦ lineDeriv ℝ (ψ : ℂ → ℝ) z v) = fun z ↦ fderiv ℝ (ψ : ℂ → ℝ) z v := by
          ext z; exact (ψ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv
        rw [this]
        exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (ψ.contDiff.fderiv_right (by simp))
      hasCompactSupport' := by
        have : (fun z ↦ lineDeriv ℝ (ψ : ℂ → ℝ) z v) = fun z ↦ fderiv ℝ (ψ : ℂ → ℝ) z v := by
          ext z; exact (ψ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv
        rw [this]
        exact HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport.isCompact
          (fun w hw ↦ (support_fderiv_subset ℝ) (by
            show fderiv ℝ (ψ : ℂ → ℝ) w ≠ 0
            intro h0; exact hw (by dsimp only; rw [h0]; rfl)))
      tsupport_subset' := fun z hz ↦ by
        have : (fun z ↦ lineDeriv ℝ (ψ : ℂ → ℝ) z v) = fun z ↦ fderiv ℝ (ψ : ℂ → ℝ) z v := by
          ext z; exact (ψ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv
        rw [this] at hz
        have hsub : Function.support (fun z ↦ fderiv ℝ (ψ : ℂ → ℝ) z v) ⊆
            tsupport (ψ : ℂ → ℝ) := fun w hw ↦
          (support_fderiv_subset ℝ) (by
            show fderiv ℝ (ψ : ℂ → ℝ) w ≠ 0
            intro h0; exact hw (by dsimp only; rw [h0]; rfl))
        exact ψ.tsupport_subset (closure_minimal hsub (isClosed_tsupport _) hz) }
  have hψv_int_fn (v : ℂ) : Integrable (fun z ↦ lineDeriv ℝ (ψ : ℂ → ℝ) z v • complexGrad φ z) :=
    (hψv_test v).integrable_smul hu_loc
  have hmain_term (v : ℂ) :
      Tendsto (fun n ↦ ∫ z, (logCutoff (ε n) z * lineDeriv ℝ (ψ : ℂ → ℝ) z v) • complexGrad φ z)
        atTop (𝓝 (∫ z, lineDeriv ℝ (ψ : ℂ → ℝ) z v • complexGrad φ z)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ ‖lineDeriv ℝ (ψ : ℂ → ℝ) z v • complexGrad φ z‖) ?_ (hψv_int_fn v).norm ?_ ?_
    · intro n
      have hfn : (fun z ↦ (logCutoff (ε n) z * lineDeriv ℝ (ψ : ℂ → ℝ) z v) • complexGrad φ z) =
          fun z ↦ logCutoff (ε n) z • (lineDeriv ℝ (ψ : ℂ → ℝ) z v • complexGrad φ z) := by
        ext z; rw [mul_smul]
      rw [hfn]
      exact (contDiff_logCutoff (hε_pos n) (hε_lt n)).continuous.aestronglyMeasurable.smul
        (hψv_int_fn v).aestronglyMeasurable
    · intro n; refine ae_of_all _ fun z ↦ ?_
      have h01 : 0 ≤ logCutoff (ε n) z ∧ logCutoff (ε n) z ≤ 1 :=
        ⟨logCutoff_nonneg _ _, logCutoff_le_one _ _⟩
      rw [mul_smul, norm_smul, Real.norm_of_nonneg h01.1]
      exact mul_le_of_le_one_left (norm_nonneg _) h01.2
    · filter_upwards [hlog_ae_one] with z hz
      simpa [one_mul] using (hz.mul_const (lineDeriv ℝ (ψ : ℂ → ℝ) z v)).smul_const (complexGrad φ z)
  have hrhs_tend :
      Tendsto (fun n ↦ -(2 : ℂ) • ∫ z, (ψn n : ℂ → ℝ) z • ((2 : ℂ)⁻¹ * (Δ φ z : ℂ)))
        atTop (𝓝 (-(2 : ℂ) • ∫ z, (ψ : ℂ → ℝ) z • ((2 : ℂ)⁻¹ * (Δ φ z : ℂ)))) := by
    refine Tendsto.const_smul ?_ _
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ ‖(ψ : ℂ → ℝ) z • ((2 : ℂ)⁻¹ * (Δ φ z : ℂ))‖) ?_ (ψ.integrable_smul hg_loc).norm ?_ ?_
    · intro n
      have hmeas_g : AEStronglyMeasurable (fun z ↦ (ψ : ℂ → ℝ) z • ((2 : ℂ)⁻¹ * (Δ φ z : ℂ))) volume :=
        (ψ.integrable_smul hg_loc).aestronglyMeasurable
      have heq_fn : (fun z ↦ (ψn n : ℂ → ℝ) z • ((2 : ℂ)⁻¹ * (Δ φ z : ℂ))) =
          fun z ↦ logCutoff (ε n) z • ((ψ : ℂ → ℝ) z • ((2 : ℂ)⁻¹ * (Δ φ z : ℂ))) := by
        ext z; change (logCutoff (ε n) z * ψ z) • _ = _; rw [mul_smul]
      rw [heq_fn]
      exact (contDiff_logCutoff (hε_pos n) (hε_lt n)).continuous.aestronglyMeasurable.smul hmeas_g
    · intro n; refine ae_of_all _ fun z ↦ ?_
      have h01 : 0 ≤ logCutoff (ε n) z ∧ logCutoff (ε n) z ≤ 1 :=
        ⟨logCutoff_nonneg _ _, logCutoff_le_one _ _⟩
      change ‖(logCutoff (ε n) z * ψ z) • _‖ ≤ _
      rw [mul_smul, norm_smul, Real.norm_of_nonneg h01.1]
      exact mul_le_of_le_one_left (norm_nonneg _) h01.2
    · filter_upwards [hlog_ae_one] with z hz
      change Tendsto (fun n ↦ (logCutoff (ε n) z * ψ z) • _) _ _
      simpa [one_mul] using (hz.mul_const (ψ z)).smul_const ((2 : ℂ)⁻¹ * (Δ φ z : ℂ))
  have hlhs_v (v : ℂ) :
      Tendsto (fun n ↦ ∫ z, lineDeriv ℝ (ψn n : ℂ → ℝ) z v • complexGrad φ z)
        atTop (𝓝 (∫ z, lineDeriv ℝ (ψ : ℂ → ℝ) z v • complexGrad φ z)) := by
    have heq (n : ℕ) : (∫ z, lineDeriv ℝ (ψn n : ℂ → ℝ) z v • complexGrad φ z) =
        (∫ z, (logCutoff (ε n) z * lineDeriv ℝ (ψ : ℂ → ℝ) z v) • complexGrad φ z) +
        (∫ z, (fderiv ℝ (logCutoff (ε n)) z v * ψ z) • complexGrad φ z) := by
      simp_rw [hderiv_ψn n v, add_smul]
      refine integral_add ?_ ?_
      · have : (fun z ↦ (logCutoff (ε n) z * lineDeriv ℝ (ψ : ℂ → ℝ) z v) • complexGrad φ z) =
            fun z ↦ logCutoff (ε n) z • (lineDeriv ℝ (ψ : ℂ → ℝ) z v • complexGrad φ z) := by
          ext z; rw [mul_smul]
        rw [this]
        have hψv_int : Integrable (fun z ↦ lineDeriv ℝ (ψ : ℂ → ℝ) z v • complexGrad φ z) :=
          hψv_int_fn v
        exact hψv_int.norm.mono'
          ((contDiff_logCutoff (hε_pos n) (hε_lt n)).continuous.aestronglyMeasurable.smul
            hψv_int.aestronglyMeasurable)
          (ae_of_all _ fun z ↦ by
            rw [norm_smul, Real.norm_of_nonneg (logCutoff_nonneg _ _)]
            exact mul_le_of_le_one_left (norm_nonneg _) (logCutoff_le_one _ _))
      · have hη_sq := (integrableOn_norm_sq_fderiv_logCutoff (hε_pos n) (hε_lt n)).mono_set
          (subset_univ (ball (0 : ℂ) r))
        have hdom := (hη_sq.add hgrad_dom_int).const_mul (max Mψ 0 * ‖v‖)
        have hind : Integrable (fun z ↦ (fderiv ℝ (logCutoff (ε n)) z v * ψ z) • complexGrad φ z) ↔
            IntegrableOn (fun z ↦ (fderiv ℝ (logCutoff (ε n)) z v * ψ z) • complexGrad φ z) (ball (0 : ℂ) r) := by
          rw [← integrable_indicator_iff measurableSet_ball]
          have : (ball (0 : ℂ) r).indicator
              (fun z ↦ (fderiv ℝ (logCutoff (ε n)) z v * ψ z) • complexGrad φ z) =
              fun z ↦ (fderiv ℝ (logCutoff (ε n)) z v * ψ z) • complexGrad φ z := by
            ext z; by_cases hz : z ∈ ball (0 : ℂ) r
            · rw [indicator_of_mem hz]
            · rw [indicator_of_notMem hz]
              have h0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (ψ.tsupport_subset h)
              simp [h0]
          rw [this]
        refine hind.mpr (hdom.mono' ((hcutoff_meas n v).restrict.smul hgrad_meas.restrict) (ae_of_all _ fun z ↦ ?_))
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have hv : |fderiv ℝ (logCutoff (ε n)) z v| ≤ ‖fderiv ℝ (logCutoff (ε n)) z‖ * ‖v‖ := by
          simpa [Real.norm_eq_abs] using (fderiv ℝ (logCutoff (ε n)) z).le_opNorm v
        have hψz : |ψ z| ≤ max Mψ 0 := hψ_le z
        have hM_nn : 0 ≤ max Mψ 0 := le_max_right _ _
        calc |fderiv ℝ (logCutoff (ε n)) z v| * |ψ z| * ‖complexGrad φ z‖
            ≤ (‖fderiv ℝ (logCutoff (ε n)) z‖ * ‖v‖) * max Mψ 0 * ‖complexGrad φ z‖ := by
              gcongr
          _ = (max Mψ 0 * ‖v‖) * (‖fderiv ℝ (logCutoff (ε n)) z‖ * ‖complexGrad φ z‖) := by ring
          _ ≤ (max Mψ 0 * ‖v‖) * (‖fderiv ℝ (logCutoff (ε n)) z‖ ^ 2 + ‖complexGrad φ z‖ ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM_nn (norm_nonneg v))
              nlinarith [sq_nonneg (‖fderiv ℝ (logCutoff (ε n)) z‖ - ‖complexGrad φ z‖)]
    simp_rw [heq]
    simpa [add_zero] using (hmain_term v).add (hcutoff_term v)
  have hlhs_tend := (hlhs_v 1).add ((hlhs_v I).const_smul I)
  have heq_t : Tendsto (fun n ↦ -(2 : ℂ) • ∫ z, (ψn n : ℂ → ℝ) z • ((2 : ℂ)⁻¹ * (Δ φ z : ℂ)))
      atTop (𝓝 ((∫ z, lineDeriv ℝ (ψ : ℂ → ℝ) z 1 • complexGrad φ z) +
        I • ∫ z, lineDeriv ℝ (ψ : ℂ → ℝ) z I • complexGrad φ z)) := by
    simpa only [hstep] using hlhs_tend
  exact tendsto_nhds_unique heq_t hrhs_tend

end ComplexGrad

/-! ## Section 5d: Two-step Heinz estimate and `L⁸` gradient bound -/

section HeinzDecay

/-- **Two-step `W^{1,4/3} → L⁴ → W^{1,4} → C⁰` estimate** for a `C²` map `H : ℂ → E` on the unit
disc satisfying `‖DH‖ ≤ 1` and `‖ΔH‖ ≤ K ‖DH‖²`. -/
private theorem laplacian_innerSL_comp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) {F : ℂ → E} {z : ℂ} (hF : ContDiffAt ℝ 2 F z) :
    Δ (fun w ↦ ⟪v, F w⟫_ℝ) z = ⟪v, Δ F z⟫_ℝ := by
  have hDf : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDfi : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ ⟪v, F w⟫_ℝ)) z :=
    (((innerSL ℝ v).contDiff.contDiffAt.comp z hF).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hDfi,
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hDf, inner_add_right]
  have hdir (u : ℂ) : fderiv ℝ (fun w ↦ fderiv ℝ (fun ζ ↦ ⟪v, F ζ⟫_ℝ) w u) z u =
      ⟪v, fderiv ℝ (fun w ↦ fderiv ℝ F w u) z u⟫_ℝ := by
    have hev : (fun w ↦ fderiv ℝ (fun ζ ↦ ⟪v, F ζ⟫_ℝ) w u) =ᶠ[𝓝 z]
        fun w ↦ (innerSL ℝ v) (fderiv ℝ F w u) := by
      filter_upwards [(hF.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt (by norm_num)] with w hw
      exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L u) ((innerSL ℝ v).hasFDerivAt.comp w hw.hasFDerivAt).fderiv
    rw [hev.fderiv_eq]
    have hdu : DifferentiableAt ℝ (fun w ↦ fderiv ℝ F w u) z :=
      (ContinuousLinearMap.apply ℝ E u).differentiableAt.comp z hDf
    exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L u) ((innerSL ℝ v).hasFDerivAt.comp z hdu.hasFDerivAt).fderiv
  rw [hdir 1, hdir I]

/-- Package `L ∘ u` as an element of `W1p volume V p` when `u : ℂ → ℂ` has weak Fréchet
derivative `D ∈ L^p(V)` and `L : ℂ →L[ℝ] ℝ` has `‖L‖ ≤ 1`. -/
private noncomputable def w1pOfComplexCLM {V : Opens ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    {u : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}
    (hu : MemLp u p (volume.restrict V))
    (hD : MemLp D p (volume.restrict V))
    (hw : TauCeti.HasWeakFDerivOn volume V u D) :
    TauCeti.W1p volume V p :=
  let g : ℂ → ℂ := fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (L.comp (D z))
  let hLu : MemLp (fun z ↦ L (u z)) p (volume.restrict V) :=
    hu.norm.mono' (L.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦
        (L.le_opNorm (u z)).trans (by simpa [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg (u z))))
  let hg : MemLp g p (volume.restrict V) := by
    have hmeas : AEStronglyMeasurable g (volume.restrict V) :=
      ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
        ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ L).continuous)).comp_aestronglyMeasurable
        hD.aestronglyMeasurable
    refine hD.norm.mono' hmeas (Eventually.of_forall fun z ↦ ?_)
    change ‖(InnerProductSpace.toDual ℝ ℂ).symm (L.comp (D z))‖ ≤ ‖D z‖
    rw [LinearIsometryEquiv.norm_map]
    exact (ContinuousLinearMap.opNorm_comp_le L (D z)).trans
      (by simpa [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg (D z)))
  TauCeti.W1p.mk (hLu.toLp (fun z ↦ L (u z))) (hg.toLp g) (by
    have h1 : TauCeti.HasWeakFDerivOn volume V (fun z ↦ L (u z)) (fun z ↦ L.comp (D z)) :=
      hw.clm_comp L
    have h2 : (fun z ↦ innerSL ℝ (g z)) = (fun z ↦ L.comp (D z)) := by
      funext z; ext v
      simp [g, InnerProductSpace.toDual_symm_apply]
    rw [← h2] at h1
    exact (h1.congr_ae hLu.coeFn_toLp.symm).congr_ae_deriv
      (hg.coeFn_toLp.symm.mono fun z hz ↦ by dsimp only; rw [hz]))

private theorem w1pOfComplexCLM_value_ae {V : Opens ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    {u : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}
    (hu : MemLp u p (volume.restrict V))
    (hD : MemLp D p (volume.restrict V))
    (hw : TauCeti.HasWeakFDerivOn volume V u D) :
    TauCeti.W1p.value (w1pOfComplexCLM L hL hu hD hw) =ᵐ[volume.restrict V] fun z ↦ L (u z) := by
  unfold w1pOfComplexCLM
  rw [TauCeti.W1p.value_mk]
  exact MemLp.coeFn_toLp _

private theorem w1pOfComplexCLM_gradient_norm_ae {V : Opens ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    {u : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}
    (hu : MemLp u p (volume.restrict V))
    (hD : MemLp D p (volume.restrict V))
    (hw : TauCeti.HasWeakFDerivOn volume V u D) :
    ∀ᵐ z ∂volume.restrict V,
      ‖TauCeti.W1p.gradient (w1pOfComplexCLM L hL hu hD hw) z‖ ≤ ‖D z‖ := by
  unfold w1pOfComplexCLM
  rw [TauCeti.W1p.gradient_mk]
  have hmeas : AEStronglyMeasurable (fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (L.comp (D z)))
      (volume.restrict V) :=
    ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
      ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ L).continuous)).comp_aestronglyMeasurable
      hD.aestronglyMeasurable
  have hg : MemLp (fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (L.comp (D z))) p (volume.restrict V) :=
    hD.norm.mono' hmeas (Eventually.of_forall fun z ↦ by
      change ‖(InnerProductSpace.toDual ℝ ℂ).symm (L.comp (D z))‖ ≤ ‖D z‖
      rw [LinearIsometryEquiv.norm_map]
      exact (ContinuousLinearMap.opNorm_comp_le L (D z)).trans
        (by simpa [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg (D z))))
  filter_upwards [hg.coeFn_toLp] with z hz
  rw [hz, LinearIsometryEquiv.norm_map]
  exact (ContinuousLinearMap.opNorm_comp_le L (D z)).trans
    (by simpa [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg (D z)))

private theorem exists_w1pOfComplexCLM {V : Opens ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    {u : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}
    (hu : MemLp u p (volume.restrict V))
    (hD : MemLp D p (volume.restrict V))
    (hw : TauCeti.HasWeakFDerivOn volume V u D) :
    ∃ w : TauCeti.W1p volume V p,
      (TauCeti.W1p.value w =ᵐ[volume.restrict V] fun z ↦ L (u z)) ∧
      (∀ᵐ z ∂volume.restrict V, ‖TauCeti.W1p.gradient w z‖ ≤ ‖D z‖) :=
  ⟨w1pOfComplexCLM L hL hu hD hw,
   w1pOfComplexCLM_value_ae L hL hu hD hw,
   w1pOfComplexCLM_gradient_norm_ae L hL hu hD hw⟩

set_option maxHeartbeats 1200000 in
private theorem norm_fderiv_zero_le_of_norm_fderiv_le_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H : ℂ → E},
      ContDiffOn ℝ 2 H (ball (0 : ℂ) 1) →
      (∀ w ∈ ball (0 : ℂ) 1, ‖fderiv ℝ H w‖ ≤ 1) →
      (∀ w ∈ ball (0 : ℂ) 1, ‖Δ H w‖ ≤ K * ‖fderiv ℝ H w‖ ^ 2) →
      ‖fderiv ℝ H 0‖ ≤ C * Real.sqrt (∫ w in ball (0 : ℂ) 1, conformalEnergyDensity H w) := by
  let d := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let U0 : Opens ℂ := ⟨ball (0 : ℂ) 1, isOpen_ball⟩
  let U1 : Opens ℂ := ⟨ball (0 : ℂ) (3 / 4), isOpen_ball⟩
  let U2 : Opens ℂ := ⟨ball (0 : ℂ) (1 / 2), isOpen_ball⟩
  have hfinU0 : IsFiniteMeasure (volume.restrict (U0 : Set ℂ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hfinU1 : IsFiniteMeasure (volume.restrict (U1 : Set ℂ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h1p43 : (1 : ℝ≥0∞) < 4 / 3 := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have h43_ne_top : (4 / 3 : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h43_le_2 : (4 / 3 : ℝ≥0∞) ≤ 2 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  obtain ⟨V1, hV1_sub, -, hV1_U0, C1, hC1⟩ :=
    TauCeti.exists_hasWeakFDerivOn_eLpNorm_le_of_hasWeakConjWirtingerDerivOn_of_le
      (F := ℂ) (p := 4 / 3) (r := 2) (U := U0) h1p43 h43_ne_top h43_le_2
      (isCompact_closedBall (0 : ℂ) (3 / 4)) (closedBall_subset_ball (by norm_num))
  have hU1_V1 : (U1 : Set ℂ) ⊆ (V1 : Set ℂ) := ball_subset_closedBall.trans hV1_sub
  have hfinV1 : IsFiniteMeasure (volume.restrict (V1 : Set ℂ)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (subset_closure.trans hV1_U0)).trans_lt measure_ball_lt_top⟩
  have hexp_sob : (4 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ ℂ : ℝ≥0∞)⁻¹ = (4 / 3 : ℝ≥0∞)⁻¹ := by
    simp only [Complex.finrank_real_complex]
    rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    have h24 : (2 : ℝ≥0∞) / 4 = (2 : ℝ≥0∞)⁻¹ := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    calc (4 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹
        = (1 : ℝ≥0∞) / 4 + 2 / 4 := by rw [one_div, h24]
      _ = (1 + 2) / 4 := (ENNReal.add_div).symm
      _ = 3 / 4 := by norm_num
  have h1p4 : (1 : ℝ≥0∞) < 4 := by norm_num
  have h4_ne_top : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨V2, hV2_sub, -, hV2_U1, C2, hC2⟩ :=
    TauCeti.exists_hasWeakFDerivOn_eLpNorm_le_of_hasWeakConjWirtingerDerivOn_of_le
      (F := ℂ) (p := 4) (r := 4) (U := U1) h1p4 h4_ne_top le_rfl
      (isCompact_closedBall (0 : ℂ) (1 / 2)) (closedBall_subset_ball (by norm_num))
  have hU2_V2 : (U2 : Set ℂ) ⊆ (V2 : Set ℂ) := ball_subset_closedBall.trans hV2_sub
  have _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  have _ : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨h1p43.le⟩
  have h2lt4 : (Module.finrank ℝ ℂ : ℝ≥0∞) < 4 := by
    simp only [Complex.finrank_real_complex]; norm_num
  obtain ⟨CM, hCM_pos, hCM⟩ :=
    TauCeti.W1p.exists_dist_preciseRepresentative_le (E := ℂ) (mu := volume) (p := 4) h2lt4
  let CS : ℝ := 2 ^ (Module.finrank ℝ ℂ + 5) * (4 : ℝ) /
    (volume.real (ball (0 : ℂ) 1)) ^ (Module.finrank ℝ ℂ : ℝ)⁻¹
  have hCS_pos : 0 < CS := by
    have : 0 < volume.real (ball (0 : ℂ) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    positivity
  let μ0 : ℝ := volume.real (ball (0 : ℂ) 1)
  let μ1 : ℝ := volume.real (ball (0 : ℂ) (3 / 4))
  let μ3 : ℝ := volume.real (ball (0 : ℂ) (1 / 8))
  have hμ0 : 0 < μ0 := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hμ1 : 0 < μ1 := ENNReal.toReal_pos (measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  have hμ3 : 0 < μ3 := ENNReal.toReal_pos (measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  have hre_norm : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [Complex.reCLM_apply, Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have him_norm : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [Complex.imCLM_apply, Real.norm_eq_abs] using Complex.abs_im_le_norm z
  let A_f0 : ℝ := (K / 2) * Real.sqrt 2
  let A_1 : ℝ := (C1 : ℝ) * (A_f0 + 1) * μ0 ^ (1 / 4 : ℝ)
  let A_L4 : ℝ := 2 * (CS * A_1 + μ1 ^ (-(1 / 4 : ℝ)))
  let A_f4 : ℝ := (K / 2) * Real.sqrt 2 * (d : ℝ) * A_L4
  let A_2 : ℝ := (C2 : ℝ) * (A_f4 + A_L4)
  let A_u0 : ℝ := 2 * (μ3 ^ (-(1 / 2 : ℝ)) + CM * A_2 * (1 / 8 : ℝ) ^ (((1 : ℝ≥0∞) - Module.finrank ℝ ℂ / 4).toNNReal : ℝ))
  let C_tot : ℝ := max 1 ((d : ℝ) * A_u0)
  refine ⟨C_tot, lt_of_lt_of_le one_pos (le_max_left _ _), fun {H} hH hDH hΔH ↦ ?_⟩
  let E_H : ℝ := ∫ w in ball (0 : ℂ) 1, conformalEnergyDensity H w
  have hEH0 : 0 ≤ E_H := integral_nonneg fun w ↦ by unfold conformalEnergyDensity; positivity
  let sE : ℝ := Real.sqrt E_H
  have hsE0 : 0 ≤ sE := Real.sqrt_nonneg _
  let Hj : Fin d → ℂ → ℝ := fun j w ↦ ⟪b j, H w⟫_ℝ
  let uj : Fin d → ℂ → ℂ := fun j ↦ complexGrad (Hj j)
  let fj : Fin d → ℂ → ℂ := fun j w ↦ (2 : ℂ)⁻¹ * (Δ (Hj j) w : ℂ)
  have hHj_cd (j : Fin d) : ContDiffOn ℝ 2 (Hj j) U0 :=
    (innerSL ℝ (b j)).contDiff.comp_contDiffOn hH
  have huj_weak (j : Fin d) : TauCeti.HasWeakConjWirtingerDerivOn volume U0 (uj j) (fj j) :=
    hasWeakConjWirtingerDerivOn_complexGrad_of_contDiffOn (hHj_cd j)
  have hnorm_fderiv_le_dens (w : ℂ) : ‖fderiv ℝ H w‖ ≤ Real.sqrt (2 * conformalEnergyDensity H w) := by
    have hL : ‖fderiv ℝ H w‖ ≤ ‖fderiv ℝ H w 1‖ + ‖fderiv ℝ H w I‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hv : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
      conv_lhs => rw [hv, map_add, map_smul, map_smul]
      calc ‖v.re • fderiv ℝ H w 1 + v.im • fderiv ℝ H w I‖
          ≤ ‖v.re • fderiv ℝ H w 1‖ + ‖v.im • fderiv ℝ H w I‖ := norm_add_le _ _
        _ = |v.re| * ‖fderiv ℝ H w 1‖ + |v.im| * ‖fderiv ℝ H w I‖ := by
            simp [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖v‖ * ‖fderiv ℝ H w 1‖ + ‖v‖ * ‖fderiv ℝ H w I‖ := by
            gcongr; exact Complex.abs_re_le_norm v; exact Complex.abs_im_le_norm v
        _ = (‖fderiv ℝ H w 1‖ + ‖fderiv ℝ H w I‖) * ‖v‖ := by ring
    have hsq : ‖fderiv ℝ H w‖ ^ 2 ≤ 2 * conformalEnergyDensity H w := by
      unfold conformalEnergyDensity
      nlinarith [sq_nonneg (‖fderiv ℝ H w 1‖ - ‖fderiv ℝ H w I‖), norm_nonneg (fderiv ℝ H w)]
    exact Real.le_sqrt_of_sq_le hsq
  have huj_le_dens (j : Fin d) (w : ℂ) (hw : w ∈ U0) :
      ‖uj j w‖ ^ 2 ≤ conformalEnergyDensity H w := by
    have hHd : DifferentiableAt ℝ H w := (hH.contDiffAt (U0.isOpen.mem_nhds hw)).differentiableAt (by norm_num)
    have hfd (v : ℂ) : fderiv ℝ (Hj j) w v = ⟪b j, fderiv ℝ H w v⟫_ℝ := by
      have hc := (innerSL ℝ (b j)).hasFDerivAt.comp w hHd.hasFDerivAt
      exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hc.fderiv
    rw [norm_complexGrad_sq, hfd 1, hfd I]
    unfold conformalEnergyDensity
    have h1 : ⟪b j, fderiv ℝ H w 1⟫_ℝ ^ 2 ≤ ‖fderiv ℝ H w 1‖ ^ 2 := by
      have := abs_real_inner_le_norm (b j) (fderiv ℝ H w 1)
      rw [b.orthonormal.1 j, one_mul] at this
      nlinarith [sq_abs ⟪b j, fderiv ℝ H w 1⟫_ℝ, abs_nonneg ⟪b j, fderiv ℝ H w 1⟫_ℝ]
    have h2 : ⟪b j, fderiv ℝ H w I⟫_ℝ ^ 2 ≤ ‖fderiv ℝ H w I‖ ^ 2 := by
      have := abs_real_inner_le_norm (b j) (fderiv ℝ H w I)
      rw [b.orthonormal.1 j, one_mul] at this
      nlinarith [sq_abs ⟪b j, fderiv ℝ H w I⟫_ℝ, abs_nonneg ⟪b j, fderiv ℝ H w I⟫_ℝ]
    linarith
  have hfj_le_fderiv (j : Fin d) (w : ℂ) (hw : w ∈ U0) :
      ‖fj j w‖ ≤ (K / 2) * ‖fderiv ℝ H w‖ := by
    have hlap : Δ (Hj j) w = ⟪b j, Δ H w⟫_ℝ :=
      laplacian_innerSL_comp (b j) (hH.contDiffAt (U0.isOpen.mem_nhds hw))
    rw [show fj j w = (2 : ℂ)⁻¹ * (Δ (Hj j) w : ℂ) from rfl, norm_mul, norm_inv,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, hlap]
    calc (2 : ℝ)⁻¹ * |⟪b j, Δ H w⟫_ℝ|
        ≤ (2 : ℝ)⁻¹ * (‖b j‖ * ‖Δ H w‖) := by gcongr; exact abs_real_inner_le_norm _ _
      _ = (1 / 2) * ‖Δ H w‖ := by rw [b.orthonormal.1 j]; ring
      _ ≤ (1 / 2) * (K * ‖fderiv ℝ H w‖ ^ 2) := by gcongr; exact hΔH w hw
      _ ≤ (K / 2) * ‖fderiv ℝ H w‖ := by
          have h1 : ‖fderiv ℝ H w‖ ^ 2 ≤ ‖fderiv ℝ H w‖ := by
            nlinarith [hDH w hw, norm_nonneg (fderiv ℝ H w)]
          nlinarith
  have hdens_int : IntegrableOn (conformalEnergyDensity H) U0 := by
    have hcont_d : ContinuousOn (conformalEnergyDensity H) U0 := by
      have hDf : ContinuousOn (fderiv ℝ H) U0 := hH.continuousOn_fderiv_of_isOpen U0.isOpen (by norm_num)
      exact (((ContinuousLinearMap.apply ℝ E 1).continuous.comp_continuousOn hDf).norm.pow 2).add
        (((ContinuousLinearMap.apply ℝ E I).continuous.comp_continuousOn hDf).norm.pow 2)
    refine (integrableOn_const (hs := measure_ball_lt_top.ne) (C := (2 : ℝ))).mono'
      (hcont_d.aestronglyMeasurable U0.isOpen.measurableSet)
      (ae_restrict_of_forall_mem U0.isOpen.measurableSet fun w hw ↦ by
        rw [Real.norm_of_nonneg (by unfold conformalEnergyDensity; positivity)]
        unfold conformalEnergyDensity
        have h1 : ‖fderiv ℝ H w 1‖ ≤ 1 := by
          calc ‖fderiv ℝ H w 1‖ ≤ ‖fderiv ℝ H w‖ * ‖(1 : ℂ)‖ := (fderiv ℝ H w).le_opNorm 1
            _ ≤ 1 * 1 := by simp [hDH w hw]
            _ = 1 := one_mul 1
        have h2 : ‖fderiv ℝ H w I‖ ≤ 1 := by
          calc ‖fderiv ℝ H w I‖ ≤ ‖fderiv ℝ H w‖ * ‖I‖ := (fderiv ℝ H w).le_opNorm I
            _ ≤ 1 * 1 := by simp [hDH w hw]
            _ = 1 := one_mul 1
        nlinarith [norm_nonneg (fderiv ℝ H w 1), norm_nonneg (fderiv ℝ H w I)])
  have huj_meas (j : Fin d) : AEStronglyMeasurable (uj j) (volume.restrict U0) :=
    (contDiffOn_complexGrad (n := 1) U0.isOpen (hHj_cd j)).continuousOn.aestronglyMeasurable
      U0.isOpen.measurableSet
  have hfj_meas (j : Fin d) : AEStronglyMeasurable (fj j) (volume.restrict U0) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      ((hHj_cd j).continuousOn_laplacian U0.isOpen))).aestronglyMeasurable
      U0.isOpen.measurableSet
  have huj_L2 (j : Fin d) :
      MemLp (uj j) 2 (volume.restrict U0) ∧
      eLpNorm (uj j) 2 (volume.restrict U0) ≤ ENNReal.ofReal sE := by
    have hle : eLpNorm (uj j) 2 (volume.restrict U0) ≤ ENNReal.ofReal sE := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (huj_meas j)]
      have hlint : ∫⁻ w in U0, ‖uj j w‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal E_H := by
        calc ∫⁻ w in U0, ‖uj j w‖ₑ ^ (2 : ℝ)
            ≤ ∫⁻ w in U0, ENNReal.ofReal (conformalEnergyDensity H w) := by
              refine lintegral_mono_ae (ae_restrict_of_forall_mem U0.isOpen.measurableSet fun w hw ↦ ?_)
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
                ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (huj_le_dens j w hw)
          _ = ENNReal.ofReal E_H :=
              (ofReal_integral_eq_lintegral_ofReal hdens_int
                (ae_of_all _ fun w ↦ by unfold conformalEnergyDensity; positivity)).symm
      calc (∫⁻ w in U0, ‖uj j w‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
          ≤ (ENNReal.ofReal E_H) ^ ((1 : ℝ) / 2) := ENNReal.rpow_le_rpow hlint (by norm_num)
        _ = ENNReal.ofReal (E_H ^ ((1 : ℝ) / 2)) := ENNReal.ofReal_rpow_of_nonneg hEH0 (by norm_num)
        _ = ENNReal.ofReal sE := by rw [← Real.sqrt_eq_rpow]
    exact ⟨hle.trans_lt ENNReal.ofReal_lt_top, hle⟩
  have hfj_L2 (j : Fin d) :
      MemLp (fj j) 2 (volume.restrict U0) ∧
      eLpNorm (fj j) 2 (volume.restrict U0) ≤ ENNReal.ofReal (A_f0 * sE) := by
    have hle : eLpNorm (fj j) 2 (volume.restrict U0) ≤ ENNReal.ofReal (A_f0 * sE) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (hfj_meas j)]
      have hlint : ∫⁻ w in U0, ‖fj j w‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (A_f0 ^ 2 * E_H) := by
        calc ∫⁻ w in U0, ‖fj j w‖ₑ ^ (2 : ℝ)
            ≤ ∫⁻ w in U0, ENNReal.ofReal (A_f0 ^ 2 * conformalEnergyDensity H w) := by
              refine lintegral_mono_ae (ae_restrict_of_forall_mem U0.isOpen.measurableSet fun w hw ↦ ?_)
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
                ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have h1 := (hfj_le_fderiv j w hw).trans (mul_le_mul_of_nonneg_left (hnorm_fderiv_le_dens w) (by positivity))
              have hsq : ‖fj j w‖ ^ 2 ≤ ((K / 2) * Real.sqrt (2 * conformalEnergyDensity H w)) ^ 2 := by
                nlinarith [norm_nonneg (fj j w),
                  mul_nonneg (by positivity : (0 : ℝ) ≤ K / 2)
                    (Real.sqrt_nonneg (2 * conformalEnergyDensity H w))]
              calc ‖fj j w‖ ^ 2
                  ≤ (K / 2) ^ 2 * (2 * conformalEnergyDensity H w) := by
                    rwa [mul_pow, Real.sq_sqrt (by unfold conformalEnergyDensity; positivity)] at hsq
                _ = A_f0 ^ 2 * conformalEnergyDensity H w := by
                    dsimp only [A_f0]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
          _ = ENNReal.ofReal (A_f0 ^ 2 * E_H) := by
              rw [← ofReal_integral_eq_lintegral_ofReal (hdens_int.const_mul (A_f0 ^ 2))
                (ae_of_all _ fun w ↦ by unfold conformalEnergyDensity; positivity),
                integral_const_mul]
              rfl
      calc (∫⁻ w in U0, ‖fj j w‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
          ≤ (ENNReal.ofReal (A_f0 ^ 2 * E_H)) ^ ((1 : ℝ) / 2) := ENNReal.rpow_le_rpow hlint (by norm_num)
        _ = ENNReal.ofReal ((A_f0 ^ 2 * E_H) ^ ((1 : ℝ) / 2)) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
        _ = ENNReal.ofReal (A_f0 * sE) := by
            rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    exact ⟨hle.trans_lt ENNReal.ofReal_lt_top, hle⟩
  have hholder_43_2 {g : ℂ → ℂ} (hg : MemLp g 2 (volume.restrict U0)) :
      eLpNorm g (4 / 3) (volume.restrict U0) ≤
        ENNReal.ofReal (μ0 ^ (1 / 4 : ℝ)) * eLpNorm g 2 (volume.restrict U0) := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 4 / 3) (q := 2) h43_le_2 hg.aestronglyMeasurable
    have hpow : (1 / (4 / 3 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = 1 / 4 := by
      rw [ENNReal.toReal_div]; norm_num
    rw [hpow, Measure.restrict_apply_univ] at this
    calc eLpNorm g (4 / 3) (volume.restrict U0)
        ≤ eLpNorm g 2 (volume.restrict U0) * volume (U0 : Set ℂ) ^ (1 / 4 : ℝ) := this
      _ = ENNReal.ofReal (μ0 ^ (1 / 4 : ℝ)) * eLpNorm g 2 (volume.restrict U0) := by
          have hv : volume (U0 : Set ℂ) = ENNReal.ofReal μ0 :=
            (ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : ℂ)) (r := 1)).ne).symm
          rw [mul_comm, hv, ENNReal.ofReal_rpow_of_nonneg hμ0.le (by norm_num)]
  -- Step 5a: `u_j ∈ W^{1, 4/3}(V1)` ⇒ `u_j ∈ L⁴(U1)` via real/imag parts + `CriticalSobolev`.
  have huj_L4 (j : Fin d) :
      MemLp (uj j) 4 (volume.restrict U1) ∧
      eLpNorm (uj j) 4 (volume.restrict U1) ≤ ENNReal.ofReal (A_L4 * sE) := by
    have hfj_43 : MemLp (fj j) (4 / 3) (volume.restrict U0) :=
      (hfj_L2 j).1.mono_exponent h43_le_2
    obtain ⟨Dj, hDj, hDj_n⟩ := hC1 (uj j) (fj j) (huj_L2 j).1 hfj_43 (huj_weak j)
    have hDj_le : eLpNorm Dj (4 / 3) (volume.restrict V1) ≤ ENNReal.ofReal (A_1 * sE) := by
      refine hDj_n.trans ?_
      have h1 := (hholder_43_2 (hfj_L2 j).1).trans (mul_le_mul_right (hfj_L2 j).2 _)
      have h2 := (huj_L2 j).2
      calc (C1 : ℝ≥0∞) * (eLpNorm (fj j) (4 / 3) (volume.restrict U0) + eLpNorm (uj j) 2 (volume.restrict U0))
          ≤ (C1 : ℝ≥0∞) * (ENNReal.ofReal (μ0 ^ (1 / 4 : ℝ)) * ENNReal.ofReal (A_f0 * sE) +
              ENNReal.ofReal sE) := by gcongr
        _ ≤ (C1 : ℝ≥0∞) * (ENNReal.ofReal (μ0 ^ (1 / 4 : ℝ)) * ENNReal.ofReal (A_f0 * sE) +
              ENNReal.ofReal (μ0 ^ (1 / 4 : ℝ)) * ENNReal.ofReal sE) := by
              gcongr
              have hμ0_ge1 : (1 : ℝ) ≤ μ0 ^ (1 / 4 : ℝ) := by
                refine Real.one_le_rpow ?_ (by norm_num)
                have hball : μ0 = Real.pi := by
                  dsimp only [μ0]
                  rw [Measure.real, Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
                    ENNReal.coe_toReal, NNReal.coe_real_pi]
                linarith [Real.pi_gt_three]
              exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr hμ0_ge1)
        _ = ENNReal.ofReal (A_1 * sE) := by
            rw [← mul_add, ← ENNReal.ofReal_add (by positivity) hsE0,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp only [A_1]; ring
    have huj_V1 : MemLp (uj j) (4 / 3) (volume.restrict V1) :=
      ((huj_L2 j).1.mono_measure (Measure.restrict_mono (subset_closure.trans hV1_U0) le_rfl)).mono_exponent h43_le_2
    have hDj_V1 : MemLp Dj (4 / 3) (volume.restrict V1) :=
      hDj_le.trans_lt ENNReal.ofReal_lt_top
    have hcomp_L4 (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
        eLpNorm (fun x ↦ L (uj j x)) 4 (volume.restrict U1) ≤
          ENNReal.ofReal ((CS * A_1 + μ1 ^ (-(1 / 4 : ℝ))) * sE) := by
      obtain ⟨wj, hval_V1, hgae⟩ := exists_w1pOfComplexCLM L hL huj_V1 hDj_V1 hDj
      have hsob := TauCeti.W1p.eLpNorm_value_sub_setAverage_le_mul_eLpNorm_gradient_of_ball_subset
        (p := 4 / 3) (pstar := 4) h4_ne_top hexp_sob hU1_V1 wj
      have hval_ae : TauCeti.W1p.value wj =ᵐ[volume.restrict U1] fun x ↦ L (uj j x) :=
        ae_restrict_of_ae_restrict_of_subset hU1_V1 hval_V1
      have hg_le : eLpNorm (TauCeti.W1p.gradient wj) (4 / 3) (volume.restrict U1) ≤
          ENNReal.ofReal (A_1 * sE) := by
        calc eLpNorm (TauCeti.W1p.gradient wj) (4 / 3) (volume.restrict U1)
            ≤ eLpNorm (TauCeti.W1p.gradient wj) (4 / 3) (volume.restrict V1) :=
              eLpNorm_mono_measure _ (Measure.restrict_mono hU1_V1 le_rfl)
          _ ≤ eLpNorm Dj (4 / 3) (volume.restrict V1) :=
              eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hgae
          _ ≤ ENNReal.ofReal (A_1 * sE) := hDj_le
      let avg : ℝ := ⨍ y in (U1 : Set ℂ), L (uj j y)
      have hsub_le : eLpNorm (fun x ↦ L (uj j x) - avg) 4 (volume.restrict U1) ≤
          ENNReal.ofReal (CS * A_1 * sE) := by
        have havg_eq : avg = ⨍ y in ball (0 : ℂ) (3 / 4), TauCeti.W1p.value wj y :=
          (average_congr hval_ae).symm
        have h1 : eLpNorm (fun x ↦ L (uj j x) - avg) 4 (volume.restrict U1) =
            eLpNorm (fun x ↦ TauCeti.W1p.value wj x - ⨍ y in ball (0 : ℂ) (3 / 4), TauCeti.W1p.value wj y)
              4 (volume.restrict U1) :=
          eLpNorm_congr_ae (hval_ae.symm.mono fun x hx ↦ by
            change L (uj j x) - avg = TauCeti.W1p.value wj x - ⨍ y in ball (0 : ℂ) (3 / 4), TauCeti.W1p.value wj y
            have hx' : L (uj j x) = TauCeti.W1p.value wj x := hx
            rw [hx', havg_eq])
        rw [h1]
        exact hsob.trans (by
          calc ENNReal.ofReal CS * eLpNorm (TauCeti.W1p.gradient wj) (4 / 3) (volume.restrict U1)
              ≤ ENNReal.ofReal CS * ENNReal.ofReal (A_1 * sE) := by gcongr
            _ = ENNReal.ofReal (CS * A_1 * sE) := by rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf)
      have havg_le : |avg| ≤ μ1 ^ (-(1 / 2 : ℝ)) * sE := by
        have hLu_L2 : MemLp (fun y ↦ L (uj j y)) 2 (volume.restrict U1) :=
          ((huj_L2 j).1.mono_measure (Measure.restrict_mono (ball_subset_ball (by norm_num)) le_rfl)).norm.mono'
            (L.continuous.comp_aestronglyMeasurable
              ((huj_L2 j).1.aestronglyMeasurable.mono_measure (Measure.restrict_mono (ball_subset_ball (by norm_num)) le_rfl)))
            (Eventually.of_forall fun z ↦
              (L.le_opNorm (uj j z)).trans (by simpa [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg (uj j z))))
        have h1 : ∫ y in U1, ‖L (uj j y)‖ ≤ μ1 ^ (1 / 2 : ℝ) * sE := by
          have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
            Real.HolderConjugate.two_two
            (ae_of_all _ fun _ ↦ zero_le_one)
            (ae_of_all _ fun y ↦ norm_nonneg (L (uj j y)))
            (memLp_const (1 : ℝ))
            (by simpa [ENNReal.ofReal_ofNat] using hLu_L2.norm)
          have hL2_u : (∫ y in U1, ‖L (uj j y)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ sE := by
            have hle_L : eLpNorm (fun y ↦ L (uj j y)) 2 (volume.restrict U1) ≤ ENNReal.ofReal sE :=
              (eLpNorm_mono_ae hLu_L2.aestronglyMeasurable (ae_of_all _ fun y ↦
                (L.le_opNorm (uj j y)).trans (by simpa [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg _)))).trans
                ((eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_ball (by norm_num)) le_rfl)).trans (huj_L2 j).2)
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hLu_L2.aestronglyMeasurable] at hle_L
            have heq : ∫⁻ y in U1, ‖L (uj j y)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ y in U1, ‖L (uj j y)‖ ^ (2 : ℝ)) := by
              rw [ofReal_integral_eq_lintegral_ofReal (by simpa [Real.rpow_two] using hLu_L2.integrable_sq)
                (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
              refine lintegral_congr fun y ↦ ?_
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
                Real.rpow_natCast, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            have hto2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
            have hint_nn : 0 ≤ ∫ y in U1, ‖L (uj j y)‖ ^ (2 : ℝ) :=
              integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
            rw [hto2, heq, ENNReal.ofReal_rpow_of_nonneg hint_nn (by norm_num)] at hle_L
            exact (ENNReal.ofReal_le_ofReal_iff hsE0).mp hle_L
          have hconst_1 : (∫ _y : ℂ in (U1 : Set ℂ), (1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = μ1 ^ (1 / 2 : ℝ) := by
            simp [μ1, U1, smul_eq_mul]
          calc ∫ y in U1, ‖L (uj j y)‖
              = ∫ y in U1, 1 * ‖L (uj j y)‖ := by simp
            _ ≤ (∫ _y in U1, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
                  (∫ y in U1, ‖L (uj j y)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
                    simpa [ENNReal.toReal_ofNat] using hcs
            _ = μ1 ^ (1 / 2 : ℝ) * (∫ y in U1, ‖L (uj j y)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by rw [hconst_1]
            _ ≤ μ1 ^ (1 / 2 : ℝ) * sE := mul_le_mul_of_nonneg_left hL2_u (by positivity)
        calc |avg| = μ1⁻¹ * |∫ y in U1, L (uj j y)| := by
              have havg_eq : avg = μ1⁻¹ * ∫ y in U1, L (uj j y) := by
                dsimp only [avg, μ1]; rw [setAverage_eq, smul_eq_mul]; rfl
              rw [havg_eq, abs_mul, abs_of_pos (inv_pos.mpr hμ1)]
          _ ≤ μ1⁻¹ * ∫ y in U1, ‖L (uj j y)‖ := by gcongr; exact abs_integral_le_integral_abs
          _ ≤ μ1⁻¹ * (μ1 ^ (1 / 2 : ℝ) * sE) := by gcongr
          _ = μ1 ^ (-(1 / 2 : ℝ)) * sE := by
              rw [← mul_assoc]; congr 1; rw [← Real.rpow_neg_one μ1, ← Real.rpow_add hμ1]; norm_num
      have hconst_le : eLpNorm (fun _ : ℂ ↦ avg) 4 (volume.restrict U1) ≤
          ENNReal.ofReal (μ1 ^ (-(1 / 4 : ℝ)) * sE) := by
        have hne : volume.restrict (U1 : Set ℂ) ≠ 0 := by
          rw [ne_eq, Measure.restrict_eq_zero]
          exact (measure_ball_pos volume (0 : ℂ) (by norm_num : (0 : ℝ) < 3 / 4)).ne'
        have hvol_U1 : volume (U1 : Set ℂ) = ENNReal.ofReal μ1 :=
          (ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : ℂ)) (r := 3 / 4)).ne).symm
        rw [eLpNorm_const _ (by norm_num) hne, Measure.restrict_apply_univ, hvol_U1,
          ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg hμ1.le (by norm_num),
          ← ENNReal.ofReal_mul (norm_nonneg _), Real.norm_eq_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        have hp : (1 / (4 : ℝ≥0∞).toReal : ℝ) = 1 / 4 := by norm_num
        rw [hp]
        calc |avg| * μ1 ^ (1 / 4 : ℝ)
            ≤ (μ1 ^ (-(1 / 2 : ℝ)) * sE) * μ1 ^ (1 / 4 : ℝ) := by gcongr
          _ = (μ1 ^ (-(1 / 2 : ℝ)) * μ1 ^ (1 / 4 : ℝ)) * sE := by ring
          _ = μ1 ^ (-(1 / 4 : ℝ)) * sE := by rw [← Real.rpow_add hμ1]; norm_num
      have hdecomp : (fun x ↦ L (uj j x)) = (fun x ↦ L (uj j x) - avg) + fun _ ↦ avg := by ext x; simp
      have hadd_4 {f g : ℂ → ℝ} {μ : Measure ℂ} :
          eLpNorm (f + g) 4 μ ≤ eLpNorm f 4 μ + eLpNorm g 4 μ :=
        eLpNorm_add_le (by norm_num)
      calc eLpNorm (fun x ↦ L (uj j x)) 4 (volume.restrict U1)
          = eLpNorm ((fun x ↦ L (uj j x) - avg) + fun _ ↦ avg) 4 (volume.restrict U1) := by rw [← hdecomp]
        _ ≤ eLpNorm (fun x ↦ L (uj j x) - avg) 4 (volume.restrict U1) +
            eLpNorm (fun _ : ℂ ↦ avg) 4 (volume.restrict U1) := hadd_4
        _ ≤ ENNReal.ofReal (CS * A_1 * sE) + ENNReal.ofReal (μ1 ^ (-(1 / 4 : ℝ)) * sE) := add_le_add hsub_le hconst_le
        _ = ENNReal.ofReal ((CS * A_1 + μ1 ^ (-(1 / 4 : ℝ))) * sE) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have hmeas_u : AEStronglyMeasurable (uj j) (volume.restrict U1) :=
      (huj_L2 j).1.aestronglyMeasurable.mono_measure (Measure.restrict_mono (ball_subset_ball (by norm_num)) le_rfl)
    have hadd_4' {f g : ℂ → ℝ} {μ : Measure ℂ} :
        eLpNorm (f + g) 4 μ ≤ eLpNorm f 4 μ + eLpNorm g 4 μ :=
      eLpNorm_add_le (by norm_num)
    have hle : eLpNorm (uj j) 4 (volume.restrict U1) ≤ ENNReal.ofReal (A_L4 * sE) := by
      calc eLpNorm (uj j) 4 (volume.restrict U1)
          ≤ eLpNorm (fun x ↦ |(uj j x).re| + |(uj j x).im|) 4 (volume.restrict U1) :=
            eLpNorm_mono_real hmeas_u (fun x ↦ Complex.norm_le_abs_re_add_abs_im (uj j x))
        _ ≤ eLpNorm (fun x ↦ |(uj j x).re|) 4 (volume.restrict U1) +
            eLpNorm (fun x ↦ |(uj j x).im|) 4 (volume.restrict U1) := hadd_4'
        _ = eLpNorm (fun x ↦ (uj j x).re) 4 (volume.restrict U1) +
            eLpNorm (fun x ↦ (uj j x).im) 4 (volume.restrict U1) := by
            rw [show (fun x ↦ |(uj j x).re|) = fun x ↦ ‖(uj j x).re‖ from rfl,
              show (fun x ↦ |(uj j x).im|) = fun x ↦ ‖(uj j x).im‖ from rfl,
              eLpNorm_norm (fun x ↦ (uj j x).re) (Complex.reCLM.continuous.comp_aestronglyMeasurable hmeas_u),
              eLpNorm_norm (fun x ↦ (uj j x).im) (Complex.imCLM.continuous.comp_aestronglyMeasurable hmeas_u)]
        _ ≤ ENNReal.ofReal ((CS * A_1 + μ1 ^ (-(1 / 4 : ℝ))) * sE) +
            ENNReal.ofReal ((CS * A_1 + μ1 ^ (-(1 / 4 : ℝ))) * sE) :=
            add_le_add (hcomp_L4 Complex.reCLM hre_norm) (hcomp_L4 Complex.imCLM him_norm)
        _ = ENNReal.ofReal (A_L4 * sE) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; dsimp only [A_L4]; ring
    exact ⟨hle.trans_lt ENNReal.ofReal_lt_top, hle⟩
  -- Step 5b: `u_j ∈ W^{1, 4}(V2)` ⇒ `‖u_j 0‖ ≤ A_u0 * sE` via real/imag parts + `InteriorMorrey`.
  have huj_0 (j : Fin d) : ‖uj j 0‖ ≤ A_u0 * sE := by
    have hfj_4_le : eLpNorm (fj j) 4 (volume.restrict U1) ≤ ENNReal.ofReal (A_f4 * sE) := by
      have hpw (w : ℂ) (hw : w ∈ U1) :
          ‖fj j w‖ ≤ (K / 2) * Real.sqrt 2 * ∑ k : Fin d, ‖uj k w‖ := by
        have hw0 : w ∈ U0 := ball_subset_ball (by norm_num) hw
        have hHd : DifferentiableAt ℝ H w := (hH.contDiffAt (U0.isOpen.mem_nhds hw0)).differentiableAt (by norm_num)
        have hdens_eq : conformalEnergyDensity H w = ∑ k : Fin d, ‖uj k w‖ ^ 2 := by
          unfold conformalEnergyDensity
          rw [← b.sum_sq_inner_right (fderiv ℝ H w 1), ← b.sum_sq_inner_right (fderiv ℝ H w I),
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hfd (v : ℂ) : fderiv ℝ (Hj k) w v = ⟪b k, fderiv ℝ H w v⟫_ℝ := by
            have hc := (innerSL ℝ (b k)).hasFDerivAt.comp w hHd.hasFDerivAt
            exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hc.fderiv
          rw [norm_complexGrad_sq, hfd 1, hfd I]
        have hsum_le : Real.sqrt (∑ k : Fin d, ‖uj k w‖ ^ 2) ≤ ∑ k : Fin d, ‖uj k w‖ := by
          refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
        calc ‖fj j w‖
            ≤ (K / 2) * ‖fderiv ℝ H w‖ := hfj_le_fderiv j w hw0
          _ ≤ (K / 2) * Real.sqrt (2 * conformalEnergyDensity H w) := by gcongr; exact hnorm_fderiv_le_dens w
          _ = (K / 2) * Real.sqrt 2 * Real.sqrt (∑ k : Fin d, ‖uj k w‖ ^ 2) := by
              rw [hdens_eq, Real.sqrt_mul (by norm_num)]; ring
          _ ≤ (K / 2) * Real.sqrt 2 * ∑ k : Fin d, ‖uj k w‖ := by gcongr
      calc eLpNorm (fj j) 4 (volume.restrict U1)
          ≤ eLpNorm (fun w ↦ (K / 2) * Real.sqrt 2 * ∑ k : Fin d, ‖uj k w‖) 4 (volume.restrict U1) :=
            eLpNorm_mono_ae_real ((hfj_meas j).mono_measure (Measure.restrict_mono (ball_subset_ball (by norm_num)) le_rfl))
              (ae_restrict_of_forall_mem U1.isOpen.measurableSet fun w hw ↦ hpw w hw)
        _ = ENNReal.ofReal ((K / 2) * Real.sqrt 2) *
              eLpNorm (fun w ↦ ∑ k : Fin d, ‖uj k w‖) 4 (volume.restrict U1) := by
            rw [show (fun w ↦ (K / 2) * Real.sqrt 2 * ∑ k : Fin d, ‖uj k w‖) =
                ((K / 2) * Real.sqrt 2) • fun w ↦ ∑ k : Fin d, ‖uj k w‖ by rfl,
              eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
        _ ≤ ENNReal.ofReal ((K / 2) * Real.sqrt 2) *
              ∑ k : Fin d, eLpNorm (fun w ↦ ‖uj k w‖) 4 (volume.restrict U1) := by
            gcongr
            rw [show (fun w ↦ ∑ k : Fin d, ‖uj k w‖) = ∑ k : Fin d, (fun w ↦ ‖uj k w‖) by ext w; simp]
            exact eLpNorm_sum_le (f := fun k w ↦ ‖uj k w‖) (p := (4 : ℝ≥0∞)) (by norm_num)
        _ ≤ ENNReal.ofReal ((K / 2) * Real.sqrt 2) *
              ∑ _k : Fin d, ENNReal.ofReal (A_L4 * sE) := by
            gcongr with k _
            rw [eLpNorm_norm _ (huj_L4 k).1.aestronglyMeasurable]; exact (huj_L4 k).2
        _ = ENNReal.ofReal (A_f4 * sE) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp only [A_f4]; ring
    have hfj_4 : MemLp (fj j) 4 (volume.restrict U1) :=
      hfj_4_le.trans_lt ENNReal.ofReal_lt_top
    obtain ⟨Dj, hDj, hDj_n⟩ := hC2 (uj j) (fj j) (huj_L4 j).1 hfj_4 ((huj_weak j).mono (ball_subset_ball (by norm_num)))
    have hDj_le : eLpNorm Dj 4 (volume.restrict V2) ≤ ENNReal.ofReal (A_2 * sE) := by
      refine hDj_n.trans ?_
      calc (C2 : ℝ≥0∞) * (eLpNorm (fj j) 4 (volume.restrict U1) + eLpNorm (uj j) 4 (volume.restrict U1))
          ≤ (C2 : ℝ≥0∞) * (ENNReal.ofReal (A_f4 * sE) + ENNReal.ofReal (A_L4 * sE)) := by
            gcongr; exact (huj_L4 j).2
        _ = ENNReal.ofReal (A_2 * sE) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp only [A_2]; ring
    have huj_V2 : MemLp (uj j) 4 (volume.restrict V2) :=
      (huj_L4 j).1.mono_measure (Measure.restrict_mono (subset_closure.trans hV2_U1) le_rfl)
    have hDj_V2 : MemLp Dj 4 (volume.restrict V2) :=
      hDj_le.trans_lt ENNReal.ofReal_lt_top
    have huj_cont : ContinuousOn (uj j) U0 :=
      (contDiffOn_complexGrad (n := 1) U0.isOpen (hHj_cd j)).continuousOn
    let α_mor : ℝ := (((1 : ℝ≥0∞) - Module.finrank ℝ ℂ / 4).toNNReal : ℝ)
    have hcomp_0 (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
        |L (uj j 0)| ≤ (μ3 ^ (-(1 / 2 : ℝ)) + CM * A_2 * (1 / 8 : ℝ) ^ α_mor) * sE := by
      obtain ⟨wj, hval_V2, hgae⟩ := exists_w1pOfComplexCLM L hL huj_V2 hDj_V2 hDj
      have hprec (x : ℂ) (hx : x ∈ ball (0 : ℂ) (1 / 8)) :
          TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value wj) x = L (uj j x) := by
        have hcont_p : ContinuousOn (TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value wj)) V2 :=
          TauCeti.W1p.continuousOn_preciseRepresentative h2lt4 wj
        have hae : TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value wj)
            =ᵐ[volume.restrict (V2 : Set ℂ)] fun z ↦ L (uj j z) :=
          (TauCeti.W1p.ae_eq_preciseRepresentative wj).symm.trans hval_V2
        exact Measure.eqOn_open_of_ae_eq hae V2.isOpen hcont_p
          (L.continuous.comp_continuousOn (huj_cont.mono (subset_closure.trans (hV2_U1.trans (ball_subset_ball (by norm_num))))))
          (hU2_V2 (ball_subset_ball (by norm_num) hx))
      have hdist_pt (x : ℂ) (hx : x ∈ ball (0 : ℂ) (1 / 8)) :
          |L (uj j 0)| ≤ |L (uj j x)| + CM * A_2 * (1 / 8 : ℝ) ^ α_mor * sE := by
        have hxy : closedBall (0 : ℂ) (2 * dist (0 : ℂ) x) ⊆ (V2 : Set ℂ) := by
          refine (closedBall_subset_closedBall ?_).trans hV2_sub
          have : dist (0 : ℂ) x < 1 / 8 := by simpa [dist_comm] using mem_ball.mp hx
          linarith
        have hmor : dist (TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value wj) 0)
            (TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value wj) x) ≤
            CM * (eLpNorm (TauCeti.W1p.gradient wj) 4 (volume.restrict (ball 0 (2 * dist 0 x)))).toReal *
              dist (0 : ℂ) x ^ α_mor := hCM wj hxy
        rw [hprec 0 (mem_ball_self (by norm_num)), hprec x hx] at hmor
        have hg_le : (eLpNorm (TauCeti.W1p.gradient wj) 4 (volume.restrict (ball 0 (2 * dist 0 x)))).toReal ≤
            A_2 * sE := by
          have h1 : eLpNorm (TauCeti.W1p.gradient wj) 4 (volume.restrict (ball 0 (2 * dist 0 x))) ≤
              ENNReal.ofReal (A_2 * sE) :=
            (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_closedBall.trans hxy) le_rfl)).trans
              ((eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hgae).trans hDj_le)
          have hA2_nn : 0 ≤ A_2 * sE := by
            have hA_f0 : 0 ≤ A_f0 := mul_nonneg (div_nonneg hK (by norm_num)) (Real.sqrt_nonneg 2)
            have hA1 : 0 ≤ A_1 := mul_nonneg (mul_nonneg C1.coe_nonneg (add_nonneg hA_f0 zero_le_one))
              (Real.rpow_nonneg hμ0.le _)
            have hAL4 : 0 ≤ A_L4 := mul_nonneg (by norm_num)
              (add_nonneg (mul_nonneg hCS_pos.le hA1) (Real.rpow_nonneg hμ1.le _))
            have hAf4 : 0 ≤ A_f4 := mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hK (by norm_num))
              (Real.sqrt_nonneg 2)) (Nat.cast_nonneg d)) hAL4
            exact mul_nonneg (mul_nonneg C2.coe_nonneg (add_nonneg hAf4 hAL4)) hsE0
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq (ENNReal.toReal_ofReal hA2_nn)
        have hd_le : dist (0 : ℂ) x ^ α_mor ≤ (1 / 8 : ℝ) ^ α_mor :=
          Real.rpow_le_rpow dist_nonneg (by simpa [dist_comm] using (mem_ball.mp hx).le) (by positivity)
        have htr : |L (uj j 0)| - |L (uj j x)| ≤ dist (L (uj j 0)) (L (uj j x)) := by
          rw [Real.dist_eq]; exact abs_sub_abs_le_abs_sub _ _
        have hmul : CM * (eLpNorm (TauCeti.W1p.gradient wj) 4 (volume.restrict (ball 0 (2 * dist 0 x)))).toReal *
            dist (0 : ℂ) x ^ α_mor ≤ CM * (A_2 * sE) * (1 / 8 : ℝ) ^ α_mor :=
          mul_le_mul (mul_le_mul_of_nonneg_left hg_le hCM_pos.le) hd_le (by positivity) (by positivity)
        have heq_rhs : CM * (A_2 * sE) * (1 / 8 : ℝ) ^ α_mor = CM * A_2 * (1 / 8 : ℝ) ^ α_mor * sE := by ring
        linarith
      have hLu_L2 : MemLp (fun x ↦ L (uj j x)) 2 (volume.restrict (ball (0 : ℂ) (1 / 8))) :=
        ((huj_L2 j).1.mono_measure (Measure.restrict_mono (ball_subset_ball (by norm_num)) le_rfl)).norm.mono'
          (L.continuous.comp_aestronglyMeasurable
            ((huj_L2 j).1.aestronglyMeasurable.mono_measure (Measure.restrict_mono (ball_subset_ball (by norm_num)) le_rfl)))
          (Eventually.of_forall fun z ↦
            (L.le_opNorm (uj j z)).trans (by simpa [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg (uj j z))))
      have hfin8 : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) (1 / 8))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have hfin8' : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 8⁻¹)) := by
        simpa only [one_div] using hfin8
      have havg_u : (∫ x in ball (0 : ℂ) (1 / 8), |L (uj j x)|) / μ3 ≤ μ3 ^ (-(1 / 2 : ℝ)) * sE := by
        have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
          Real.HolderConjugate.two_two
          (ae_of_all _ fun _ ↦ zero_le_one)
          (ae_of_all _ fun x ↦ abs_nonneg (L (uj j x)))
          (memLp_const (1 : ℝ))
          (by simpa [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hLu_L2.norm)
        have hL2_u : (∫ x in ball (0 : ℂ) (1 / 8), |L (uj j x)| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ sE := by
          have hle_L : eLpNorm (fun x ↦ L (uj j x)) 2 (volume.restrict (ball (0 : ℂ) (1 / 8))) ≤ ENNReal.ofReal sE :=
            (eLpNorm_mono_ae hLu_L2.aestronglyMeasurable (ae_of_all _ fun x ↦
              (L.le_opNorm (uj j x)).trans (by simpa [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg _)))).trans
              ((eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_ball (by norm_num)) le_rfl)).trans (huj_L2 j).2)
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hLu_L2.aestronglyMeasurable] at hle_L
          have heq : ∫⁻ x in ball (0 : ℂ) (1 / 8), ‖L (uj j x)‖ₑ ^ (2 : ℝ) =
              ENNReal.ofReal (∫ x in ball (0 : ℂ) (1 / 8), |L (uj j x)| ^ (2 : ℝ)) := by
            rw [ofReal_integral_eq_lintegral_ofReal (by simpa [Real.rpow_two, sq_abs] using hLu_L2.integrable_sq)
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
            refine lintegral_congr fun x ↦ ?_
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
              Real.rpow_natCast, ← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
          have hto2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
          have hint_nn : 0 ≤ ∫ x in ball (0 : ℂ) (1 / 8), |L (uj j x)| ^ (2 : ℝ) :=
            integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
          rw [hto2, heq, ENNReal.ofReal_rpow_of_nonneg hint_nn (by norm_num)] at hle_L
          exact (ENNReal.ofReal_le_ofReal_iff hsE0).mp hle_L
        have hconst_1 : (∫ _x : ℂ in ball (0 : ℂ) (1 / 8), (1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = μ3 ^ (1 / 2 : ℝ) := by
          simp [μ3, smul_eq_mul]
        have hle_i : ∫ x in ball (0 : ℂ) (1 / 8), |L (uj j x)| ≤ μ3 ^ (1 / 2 : ℝ) * sE := by
          calc ∫ x in ball (0 : ℂ) (1 / 8), |L (uj j x)|
              = ∫ x in ball (0 : ℂ) (1 / 8), 1 * |L (uj j x)| := by simp
            _ ≤ (∫ _x in ball (0 : ℂ) (1 / 8), (1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
                  (∫ x in ball (0 : ℂ) (1 / 8), |L (uj j x)| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
                    simpa [ENNReal.toReal_ofNat] using hcs
            _ = μ3 ^ (1 / 2 : ℝ) * (∫ x in ball (0 : ℂ) (1 / 8), |L (uj j x)| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by rw [hconst_1]
            _ ≤ μ3 ^ (1 / 2 : ℝ) * sE := mul_le_mul_of_nonneg_left hL2_u (by positivity)
        calc (∫ x in ball (0 : ℂ) (1 / 8), |L (uj j x)|) / μ3
            ≤ (μ3 ^ (1 / 2 : ℝ) * sE) / μ3 := by gcongr
          _ = μ3 ^ (-(1 / 2 : ℝ)) * sE := by
              rw [div_eq_mul_inv, mul_right_comm]; congr 1; rw [← Real.rpow_neg_one μ3, ← Real.rpow_add hμ3]; norm_num
      have hLu_int : IntegrableOn (fun x ↦ |L (uj j x)|) (ball (0 : ℂ) (1 / 8)) :=
        (hLu_L2.integrable one_le_two).abs
      have hint_pt := setIntegral_mono_on
        (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hLu_int.add (integrableOn_const (hs := measure_ball_lt_top.ne)))
        measurableSet_ball hdist_pt
      change ∫ _x in ball (0 : ℂ) (1 / 8), |L (uj j 0)| ≤
        ∫ x in ball (0 : ℂ) (1 / 8), (|L (uj j x)| + CM * A_2 * (1 / 8 : ℝ) ^ α_mor * sE) at hint_pt
      rw [setIntegral_const, smul_eq_mul,
        integral_add hLu_int (integrableOn_const (hs := measure_ball_lt_top.ne)),
        setIntegral_const, smul_eq_mul] at hint_pt
      have hdiv := (div_le_div_iff_of_pos_right hμ3).mpr hint_pt
      rw [mul_div_cancel_left₀ _ hμ3.ne', add_div, mul_div_cancel_left₀ _ hμ3.ne'] at hdiv
      linarith
    have hre : |(uj j 0).re| ≤ (μ3 ^ (-(1 / 2 : ℝ)) + CM * A_2 * (1 / 8 : ℝ) ^ α_mor) * sE :=
      hcomp_0 Complex.reCLM hre_norm
    have him : |(uj j 0).im| ≤ (μ3 ^ (-(1 / 2 : ℝ)) + CM * A_2 * (1 / 8 : ℝ) ^ α_mor) * sE :=
      hcomp_0 Complex.imCLM him_norm
    have htri := Complex.norm_le_abs_re_add_abs_im (uj j 0)
    have hAu0 : A_u0 = 2 * (μ3 ^ (-(1 / 2 : ℝ)) + CM * A_2 * (1 / 8 : ℝ) ^ α_mor) := rfl
    rw [hAu0]; linarith
  -- Reconstruct `‖fderiv ℝ H 0‖ ≤ ∑ j, ‖uj j 0‖`.
  have hrecon : ‖fderiv ℝ H 0‖ ≤ ∑ j : Fin d, ‖uj j 0‖ := by
    have hHd : DifferentiableAt ℝ H 0 := (hH.contDiffAt (U0.isOpen.mem_nhds (mem_ball_self one_pos))).differentiableAt (by norm_num)
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
    have hsq : ‖fderiv ℝ H 0 v‖ ^ 2 ≤ (∑ j : Fin d, ‖uj j 0‖) ^ 2 * ‖v‖ ^ 2 := by
      rw [← b.sum_sq_norm_inner_right (fderiv ℝ H 0 v)]
      have hterm (j : Fin d) : ‖⟪b j, fderiv ℝ H 0 v⟫_ℝ‖ ≤ ‖uj j 0‖ * ‖v‖ := by
        have hfd (w : ℂ) : fderiv ℝ (Hj j) 0 w = ⟪b j, fderiv ℝ H 0 w⟫_ℝ := by
          have hc := (innerSL ℝ (b j)).hasFDerivAt.comp 0 hHd.hasFDerivAt
          exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L w) hc.fderiv
        have hv : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
        have heq : ⟪b j, fderiv ℝ H 0 v⟫_ℝ = (uj j 0 * v).re := by
          conv_lhs => rw [hv, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right, real_inner_smul_right]
          rw [← hfd 1, ← hfd I]
          dsimp only [uj, complexGrad]
          simp [Complex.mul_re, Complex.mul_im]; ring
        rw [heq, Real.norm_eq_abs]
        calc |(uj j 0 * v).re| ≤ ‖uj j 0 * v‖ := Complex.abs_re_le_norm _
          _ = ‖uj j 0‖ * ‖v‖ := norm_mul _ _
      calc ∑ j : Fin d, ‖⟪b j, fderiv ℝ H 0 v⟫_ℝ‖ ^ 2
          ≤ ∑ j : Fin d, (‖uj j 0‖ * ‖v‖) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hterm j) 2
        _ = (∑ j : Fin d, ‖uj j 0‖ ^ 2) * ‖v‖ ^ 2 := by simp_rw [mul_pow, ← Finset.sum_mul]
        _ ≤ (∑ j : Fin d, ‖uj j 0‖) ^ 2 * ‖v‖ ^ 2 := by
            gcongr; exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    nlinarith [norm_nonneg (fderiv ℝ H 0 v),
      mul_nonneg (Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ norm_nonneg (uj j 0)) (norm_nonneg v)]
  calc ‖fderiv ℝ H 0‖ ≤ ∑ j : Fin d, ‖uj j 0‖ := hrecon
    _ ≤ ∑ _j : Fin d, A_u0 * sE := Finset.sum_le_sum fun j _ ↦ huj_0 j
    _ = ((d : ℝ) * A_u0) * sE := by simp [mul_assoc]
    _ ≤ C_tot * sE := by gcongr; exact le_max_right _ _

/-- **Rescaling invariance of the Dirichlet energy** on a disc. -/
private theorem integral_conformalEnergyDensity_rescale
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : ℂ → E} {z : ℂ} {s : ℝ} (hs : 0 < s)
    (hF : DifferentiableOn ℝ F (ball z s)) :
    ∫ w in ball (0 : ℂ) 1, conformalEnergyDensity (fun w ↦ F (z + (s : ℂ) * w)) w =
      ∫ ζ in ball z s, conformalEnergyDensity F ζ := by
  let g : ℂ → ℂ := fun w ↦ z + (s : ℂ) * w
  have hpt (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
      conformalEnergyDensity (fun w ↦ F (g w)) w = s ^ 2 * conformalEnergyDensity F (g w) := by
    have hgw : g w ∈ ball z s := by
      rw [mem_ball, dist_eq_norm, show g w - z = (s : ℂ) * w by ring, norm_mul,
        Complex.norm_of_nonneg hs.le]
      nlinarith [mem_ball_zero_iff.mp hw]
    have hgd : HasFDerivAt g (s • ContinuousLinearMap.id ℝ ℂ) w := by
      have h1 : HasFDerivAt (fun ζ : ℂ ↦ s • ζ) (s • ContinuousLinearMap.id ℝ ℂ) w :=
        (hasFDerivAt_id (𝕜 := ℝ) w).const_smul s
      have h2 : g = fun ζ ↦ z + s • ζ := by ext ζ; simp [g, Complex.real_smul]
      rw [h2]
      have h3 : HasFDerivAt (fun ζ : ℂ ↦ z + s • ζ) (0 + s • ContinuousLinearMap.id ℝ ℂ) w :=
        (hasFDerivAt_const z w).add h1
      simpa [zero_add] using h3
    have hFd : HasFDerivAt F (fderiv ℝ F (g w)) (g w) :=
      (hF.differentiableAt (isOpen_ball.mem_nhds hgw)).hasFDerivAt
    have hcomp : fderiv ℝ (fun w ↦ F (g w)) w = s • fderiv ℝ F (g w) := by
      have hf : fderiv ℝ (F ∘ g) w = (fderiv ℝ F (g w)).comp (s • ContinuousLinearMap.id ℝ ℂ) :=
        (hFd.comp w hgd).fderiv
      change fderiv ℝ (F ∘ g) w = _
      rw [hf]; ext v; simp [smul_apply]
    unfold conformalEnergyDensity
    rw [hcomp]
    simp only [smul_apply, norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
    ring
  rw [setIntegral_congr_fun measurableSet_ball hpt, integral_const_mul]
  have hscale : ∫ w in ball (0 : ℂ) 1, conformalEnergyDensity F (z + (s : ℂ) * w) =
      s ^ (-2 : ℤ) * ∫ ζ in ball z s, conformalEnergyDensity F ζ := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    have hfun : (fun w : ℂ ↦ (ball (0 : ℂ) 1).indicator (fun w ↦ conformalEnergyDensity F (z + (s : ℂ) * w)) w) =
        fun w ↦ (ball (0 : ℂ) s).indicator (fun ζ ↦ conformalEnergyDensity F (z + ζ)) (s • w) := by
      ext w
      by_cases hw : w ∈ ball (0 : ℂ) 1
      · have hsw : s • w ∈ ball (0 : ℂ) s := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.le]
          nlinarith [mem_ball_zero_iff.mp hw]
        rw [indicator_of_mem hw, indicator_of_mem hsw, Complex.real_smul]
      · have hsw : s • w ∉ ball (0 : ℂ) s := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.le]
          intro h; apply hw; rw [mem_ball_zero_iff]; nlinarith
        rw [indicator_of_notMem hw, indicator_of_notMem hsw]
    rw [hfun, Measure.integral_comp_smul]
    simp only [Complex.finrank_real_complex, smul_eq_mul, zpow_neg, zpow_two,
      sq, abs_of_pos (inv_pos.mpr (mul_pos hs hs))]
    congr 1
    have hmp : MeasurePreserving (fun ζ : ℂ ↦ z + ζ) volume volume := measurePreserving_add_left volume z
    have hpre : (fun ζ : ℂ ↦ z + ζ) ⁻¹' ball z s = ball (0 : ℂ) s := by
      ext ζ; simp [mem_ball, dist_eq_norm]
    rw [integral_indicator measurableSet_ball, integral_indicator measurableSet_ball]
    have := hmp.setIntegral_preimage_emb (Homeomorph.addLeft z).measurableEmbedding
      (conformalEnergyDensity F) (ball z s)
    rwa [hpre] at this
  rw [hscale, ← mul_assoc]
  have hs2 : s ^ 2 * s ^ (-2 : ℤ) = 1 := by
    rw [show (s ^ 2 : ℝ) = s ^ (2 : ℤ) by norm_num, ← zpow_add₀ hs.ne']; norm_num
  rw [hs2, one_mul]

/-- Affine rescaling helper for `fderiv`, `Δ`, and quadratic Laplacian bound `‖ΔF‖ ≤ K ‖DF‖²`. -/
private theorem fderiv_affine_rescale
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : ℂ → E} {z₀ : ℂ} {s : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℝ F U) {w : ℂ} (hw : z₀ + (s : ℂ) * w ∈ U) :
    fderiv ℝ (fun ζ ↦ F (z₀ + (s : ℂ) * ζ)) w = s • fderiv ℝ F (z₀ + (s : ℂ) * w) := by
  have hgd : HasFDerivAt (fun ζ : ℂ ↦ z₀ + (s : ℂ) * ζ) (s • ContinuousLinearMap.id ℝ ℂ) w := by
    have h1 : HasFDerivAt (fun ζ : ℂ ↦ s • ζ) (s • ContinuousLinearMap.id ℝ ℂ) w :=
      (hasFDerivAt_id (𝕜 := ℝ) w).const_smul s
    have h2 : (fun ζ : ℂ ↦ z₀ + (s : ℂ) * ζ) = fun ζ ↦ z₀ + s • ζ := by
      ext ζ; rw [Complex.real_smul]
    rw [h2]
    have h3 : HasFDerivAt (fun ζ : ℂ ↦ z₀ + s • ζ) (0 + s • ContinuousLinearMap.id ℝ ℂ) w :=
      (hasFDerivAt_const z₀ w).add h1
    simpa [zero_add] using h3
  have hFd : HasFDerivAt F (fderiv ℝ F (z₀ + (s : ℂ) * w)) (z₀ + (s : ℂ) * w) :=
    (hF.differentiableAt (hU.mem_nhds hw)).hasFDerivAt
  have hf : fderiv ℝ (F ∘ fun ζ ↦ z₀ + (s : ℂ) * ζ) w =
      (fderiv ℝ F (z₀ + (s : ℂ) * w)).comp (s • ContinuousLinearMap.id ℝ ℂ) :=
    (hFd.comp w hgd).fderiv
  change fderiv ℝ (F ∘ fun ζ ↦ z₀ + (s : ℂ) * ζ) w = _
  rw [hf]
  ext v; simp [smul_apply]

private theorem norm_laplacian_affine_rescale_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : ℂ → E} {z₀ : ℂ} {s K : ℝ} (hs : 0 < s) {U : Set ℂ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 F U) {w : ℂ} (hw : z₀ + (s : ℂ) * w ∈ U)
    (hΔ : ‖Δ F (z₀ + (s : ℂ) * w)‖ ≤ K * ‖fderiv ℝ F (z₀ + (s : ℂ) * w)‖ ^ 2) :
    ‖Δ (fun ζ ↦ F (z₀ + (s : ℂ) * ζ)) w‖ ≤
      K * ‖fderiv ℝ (fun ζ ↦ F (z₀ + (s : ℂ) * ζ)) w‖ ^ 2 := by
  let g : ℂ → ℂ := fun ζ ↦ z₀ + (s : ℂ) * ζ
  have hgc : Continuous g := continuous_const.add (continuous_const.mul continuous_id)
  have hV_open : IsOpen (g ⁻¹' U) := hU.preimage hgc
  have hGV : ContDiffOn ℝ 2 (fun ζ ↦ F (g ζ)) (g ⁻¹' U) :=
    hF.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn fun _ h ↦ h
  have hGD2 : DifferentiableAt ℝ (fderiv ℝ (fun ζ ↦ F (g ζ))) w :=
    ((hGV.contDiffAt (hV_open.mem_nhds hw)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hFD2 : DifferentiableAt ℝ (fderiv ℝ F) (g w) :=
    ((hF.contDiffAt (hU.mem_nhds hw)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdir (v : ℂ) : fderiv ℝ (fun ζ ↦ fderiv ℝ (fun η ↦ F (g η)) ζ v) w v =
      (s ^ 2) • fderiv ℝ (fun η ↦ fderiv ℝ F η v) (g w) v := by
    have hev : (fun ζ ↦ fderiv ℝ (fun η ↦ F (g η)) ζ v) =ᶠ[𝓝 w]
        fun ζ ↦ s • fderiv ℝ F (g ζ) v := by
      filter_upwards [hV_open.mem_nhds hw] with ζ hζ
      rw [fderiv_affine_rescale hU (hF.differentiableOn (by norm_num)) hζ]; rfl
    rw [hev.fderiv_eq]
    have hgd : HasFDerivAt g (s • ContinuousLinearMap.id ℝ ℂ) w := by
      have h1 : HasFDerivAt (fun ζ : ℂ ↦ s • ζ) (s • ContinuousLinearMap.id ℝ ℂ) w :=
        (hasFDerivAt_id (𝕜 := ℝ) w).const_smul s
      have h2 : g = fun ζ ↦ z₀ + s • ζ := by ext ζ; simp [g, Complex.real_smul]
      rw [h2]
      have h3 : HasFDerivAt (fun ζ : ℂ ↦ z₀ + s • ζ) (0 + s • ContinuousLinearMap.id ℝ ℂ) w :=
        (hasFDerivAt_const z₀ w).add h1
      simpa [zero_add] using h3
    have hfv : HasFDerivAt (fun η ↦ fderiv ℝ F η v)
        (fderiv ℝ (fun η ↦ fderiv ℝ F η v) (g w)) (g w) :=
      ((ContinuousLinearMap.apply ℝ E v).differentiableAt.comp _ hFD2).hasFDerivAt
    have hf : fderiv ℝ (fun ζ ↦ s • fderiv ℝ F (g ζ) v) w =
        s • ((fderiv ℝ (fun η ↦ fderiv ℝ F η v) (g w)).comp (s • ContinuousLinearMap.id ℝ ℂ)) :=
      ((hfv.comp w hgd).const_smul s).fderiv
    rw [hf]
    simp [smul_apply, sq, mul_smul]
  have hlap_eq : Δ (fun ζ ↦ F (g ζ)) w = (s ^ 2) • Δ F (g w) := by
    rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hGD2,
      TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hFD2,
      hdir 1, hdir I, smul_add]
  rw [hlap_eq, norm_smul, Real.norm_of_nonneg (sq_nonneg s),
    fderiv_affine_rescale hU (hF.differentiableOn (by norm_num)) hw,
    norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
  nlinarith [sq_nonneg s]

private theorem integrableOn_conformalEnergyDensity_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : ℂ → E} {U : Set ℂ} {c : ℂ} {r : ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 F U) (hcb : closedBall c r ⊆ U) :
    IntegrableOn (conformalEnergyDensity F) (ball c r) := by
  have hDf := (hF.continuousOn_fderiv_of_isOpen hU (by norm_num)).mono hcb
  have hcont : ContinuousOn (conformalEnergyDensity F) (closedBall c r) :=
    (((ContinuousLinearMap.apply ℝ E 1).continuous.comp_continuousOn hDf).norm.pow 2).add
      (((ContinuousLinearMap.apply ℝ E I).continuous.comp_continuousOn hDf).norm.pow 2)
  exact (hcont.integrableOn_compact (isCompact_closedBall c r)).mono_set ball_subset_closedBall

/-- **Pointwise Heinz gradient estimate** from Morrey energy decay `D_z(ρ) ≤ C₁ ρ^(7/4)` and the
quadratic Laplacian bound `‖ΔF‖ ≤ K ‖DF‖²`. -/
private theorem heinz_gradient_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℂ → E} {ρ₀ C₁ K : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1 / 4) (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K)
    (hsmooth : ContDiffOn ℝ 2 F (ball (0 : ℂ) 1 \ {0}))
    (hΔ : ∀ z ∈ ball (0 : ℂ) (3 / 4) \ {0}, ‖Δ F z‖ ≤ K * ‖fderiv ℝ F z‖ ^ 2)
    (hdecay : ∀ z₀ ∈ closedBall (0 : ℂ) (1 / 2), ∀ ρ ∈ Ioc 0 ρ₀,
      ∫ z in ball z₀ ρ, conformalEnergyDensity F z ≤ C₁ * ρ ^ (7 / 4 : ℝ)) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ ρ₀ ∧ ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ z ∈ ball (0 : ℂ) ρ₁ \ {0}, ‖fderiv ℝ F z‖ ≤ C₂ * ‖z‖ ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨CH, hCH_pos, hCH⟩ := norm_fderiv_zero_le_of_norm_fderiv_le_one (E := E) hK
  let εH : ℝ := 1 / (4 * CH)
  have hεH : 0 < εH := by positivity
  let ρ₁ : ℝ := min ρ₀ ((εH ^ 2 / (C₁ + 1)) ^ (4 / 7 : ℝ))
  have hρ₁ : 0 < ρ₁ := lt_min hρ₀ (Real.rpow_pos_of_pos (by positivity) _)
  have hρ₁_le : ρ₁ ≤ ρ₀ := min_le_left _ _
  have hsmall : C₁ * ρ₁ ^ (7 / 4 : ℝ) ≤ εH ^ 2 := by
    have h1 : ρ₁ ^ (7 / 4 : ℝ) ≤ ((εH ^ 2 / (C₁ + 1)) ^ (4 / 7 : ℝ)) ^ (7 / 4 : ℝ) :=
      Real.rpow_le_rpow hρ₁.le (min_le_right _ _) (by norm_num)
    rw [← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    calc C₁ * ρ₁ ^ (7 / 4 : ℝ) ≤ C₁ * (εH ^ 2 / (C₁ + 1)) := by gcongr
      _ ≤ (C₁ + 1) * (εH ^ 2 / (C₁ + 1)) := by gcongr; linarith
      _ = εH ^ 2 := mul_div_cancel₀ _ (by positivity)
  let C₂ : ℝ := 4 * CH * Real.sqrt C₁ * (2 : ℝ) ^ (1 / 8 : ℝ)
  refine ⟨ρ₁, hρ₁, hρ₁_le, C₂, by positivity, fun z hz ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
  have hz_lt : ‖z‖ < ρ₁ := mem_ball_zero_iff.mp hz.1
  let s : ℝ := ‖z‖ / 2
  have hs_pos : 0 < s := half_pos hz_pos
  have hs_le_ρ₁ : s ≤ ρ₁ := by dsimp only [s]; linarith
  have hcb_sub34 : closedBall z s ⊆ ball (0 : ℂ) (3 / 4) \ {0} := by
    intro w hw
    have hwz : ‖w - z‖ ≤ s := mem_closedBall_iff_norm.mp hw
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
      linarith [hρ₁_le, hρ₀_le]
    · intro h0; subst h0
      rw [zero_sub, norm_neg] at hwz
      dsimp only [s] at hwz
      linarith
  have hball_sub34 : ball z s ⊆ ball (0 : ℂ) (3 / 4) \ {0} :=
    ball_subset_closedBall.trans hcb_sub34
  have hball_sub : ball z s ⊆ ball (0 : ℂ) 1 \ {0} :=
    hball_sub34.trans fun w hw ↦ ⟨ball_subset_ball (by norm_num) hw.1, hw.2⟩
  have hU_open : IsOpen (ball (0 : ℂ) (3 / 4) \ {0}) := (isOpen_ball.inter isClosed_singleton.isOpen_compl)
  have hF_34 : ContDiffOn ℝ 2 F (ball (0 : ℂ) (3 / 4) \ {0}) :=
    hsmooth.mono fun w hw ↦ ⟨ball_subset_ball (by norm_num) hw.1, hw.2⟩
  let G : ℂ → E := fun w ↦ F (z + (s : ℂ) * w)
  have hG_mem (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : z + (s : ℂ) * w ∈ ball (0 : ℂ) (3 / 4) \ {0} :=
    hball_sub34 (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hs_pos.le]
      nlinarith [mem_ball_zero_iff.mp hw])
  have hG_smooth : ContDiffOn ℝ 2 G (ball (0 : ℂ) 1) :=
    hF_34.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn hG_mem
  have hG_fd (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
      fderiv ℝ G w = s • fderiv ℝ F (z + (s : ℂ) * w) :=
    fderiv_affine_rescale hU_open (hF_34.differentiableOn (by norm_num)) (hG_mem w hw)
  have hG_Δ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
      ‖Δ G w‖ ≤ K * ‖fderiv ℝ G w‖ ^ 2 :=
    norm_laplacian_affine_rescale_le hs_pos hU_open hF_34 (hG_mem w hw) (hΔ _ (hG_mem w hw))
  have hE_G : ∫ w in ball (0 : ℂ) 1, conformalEnergyDensity G w ≤ C₁ * s ^ (7 / 4 : ℝ) := by
    rw [integral_conformalEnergyDensity_rescale hs_pos (hsmooth.differentiableOn (by norm_num) |>.mono hball_sub)]
    exact hdecay z (by rw [mem_closedBall, dist_zero_right]; linarith [hρ₁_le, hρ₀_le]) s ⟨hs_pos, hs_le_ρ₁.trans hρ₁_le⟩
  have hE_G_small : ∫ w in ball (0 : ℂ) 1, conformalEnergyDensity G w ≤ εH ^ 2 :=
    hE_G.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs_pos.le hs_le_ρ₁ (by norm_num)) hC₁).trans hsmall)
  have hG_int_ball : IntegrableOn (conformalEnergyDensity G) (ball (0 : ℂ) 1) := by
    have hF_int : IntegrableOn (conformalEnergyDensity F) (ball z s) :=
      integrableOn_conformalEnergyDensity_of_contDiffOn hU_open hF_34 hcb_sub34
    have hpt (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
        conformalEnergyDensity G w = s ^ 2 * conformalEnergyDensity F (z + (s : ℂ) * w) := by
      unfold conformalEnergyDensity; rw [hG_fd w hw]
      simp [norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow]; ring
    have hcont_c : ContinuousOn (fun w ↦ s ^ 2 * conformalEnergyDensity F (z + (s : ℂ) * w))
        (closedBall (0 : ℂ) 1) := by
      have hmap : ∀ w ∈ closedBall (0 : ℂ) 1, z + (s : ℂ) * w ∈ closedBall z s := fun w hw ↦ by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hs_pos.le]
        nlinarith [mem_closedBall_zero_iff.mp hw]
      have hDf := (hF_34.continuousOn_fderiv_of_isOpen hU_open (by norm_num)).comp
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        (fun w hw ↦ hcb_sub34 (hmap w hw))
      exact continuousOn_const.mul
        ((((ContinuousLinearMap.apply ℝ E 1).continuous.comp_continuousOn hDf).norm.pow 2).add
          (((ContinuousLinearMap.apply ℝ E I).continuous.comp_continuousOn hDf).norm.pow 2))
    exact ((hcont_c.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall).congr_fun
      (fun w hw ↦ (hpt w hw).symm) measurableSet_ball
  -- Point-picking on `closedBall 0 (1/2)`: maximize `φ(w) = (1/2 - ‖w‖) * ‖fderiv ℝ G w‖`.
  let φ : ℂ → ℝ := fun w ↦ (1 / 2 - ‖w‖) * ‖fderiv ℝ G w‖
  have hφ_cont : ContinuousOn φ (closedBall (0 : ℂ) (1 / 2)) :=
    (continuousOn_const.sub continuous_norm.continuousOn).mul
      (((hG_smooth.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono
        (closedBall_subset_ball (by norm_num))).norm)
  obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn
    (nonempty_closedBall.mpr (by norm_num)) hφ_cont
  have hμ_le_one : φ w₀ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hd_pos : 0 < 1 / 2 - ‖w₀‖ := by
      have hnn : 0 ≤ 1 / 2 - ‖w₀‖ := by linarith [mem_closedBall_zero_iff.mp hw₀_mem]
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · exfalso
        have hφ0 : φ w₀ = 0 := by dsimp only [φ]; rw [← h0, zero_mul]
        linarith
      · exact hpos
    have hg0_pos : 0 < ‖fderiv ℝ G w₀‖ := by
      by_contra h0; push Not at h0
      have hle : φ w₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd_pos.le h0
      linarith
    let r : ℝ := 1 / (2 * ‖fderiv ℝ G w₀‖)
    have hr_pos : 0 < r := by positivity
    have hr_lt : r < (1 / 2 - ‖w₀‖) / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      dsimp only [φ] at hgt; linarith
    let H : ℂ → E := fun ζ ↦ G (w₀ + (r : ℂ) * ζ)
    have hsub_H (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) :
        w₀ + (r : ℂ) * ζ ∈ ball (0 : ℂ) (1 / 2) := by
      rw [mem_ball_zero_iff]
      have h1 : ‖w₀ + (r : ℂ) * ζ‖ ≤ ‖w₀‖ + r * ‖ζ‖ := by
        simpa [norm_mul, Complex.norm_of_nonneg hr_pos.le, abs_of_pos hr_pos] using norm_add_le w₀ ((r : ℂ) * ζ)
      nlinarith [mem_ball_zero_iff.mp hζ]
    have hH_mem (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : w₀ + (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 :=
      ball_subset_ball (by norm_num) (hsub_H ζ hζ)
    have hH_cd : ContDiffOn ℝ 2 H (ball (0 : ℂ) 1) :=
      hG_smooth.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn hH_mem
    have hH_fd (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) :
        fderiv ℝ H ζ = r • fderiv ℝ G (w₀ + (r : ℂ) * ζ) :=
      fderiv_affine_rescale isOpen_ball (hG_smooth.differentiableOn (by norm_num)) (hH_mem ζ hζ)
    have hH_d_le (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : ‖fderiv ℝ H ζ‖ ≤ 1 := by
      have hmax : φ (w₀ + (r : ℂ) * ζ) ≤ φ w₀ := hw₀_max (ball_subset_closedBall (hsub_H ζ hζ))
      have hrad : (1 / 2 - ‖w₀‖) / 2 ≤ 1 / 2 - ‖w₀ + (r : ℂ) * ζ‖ := by
        have h1 : ‖w₀ + (r : ℂ) * ζ‖ ≤ ‖w₀‖ + r * ‖ζ‖ := by
          simpa [norm_mul, Complex.norm_of_nonneg hr_pos.le, abs_of_pos hr_pos] using norm_add_le w₀ ((r : ℂ) * ζ)
        nlinarith [mem_ball_zero_iff.mp hζ]
      have hle_G : ‖fderiv ℝ G (w₀ + (r : ℂ) * ζ)‖ ≤ 2 * ‖fderiv ℝ G w₀‖ := by
        dsimp only [φ] at hmax; nlinarith [norm_nonneg (fderiv ℝ G (w₀ + (r : ℂ) * ζ))]
      rw [hH_fd ζ hζ, norm_smul, Real.norm_of_nonneg hr_pos.le]
      calc r * ‖fderiv ℝ G (w₀ + (r : ℂ) * ζ)‖
          ≤ r * (2 * ‖fderiv ℝ G w₀‖) := by gcongr
        _ = 1 := by dsimp only [r]; field_simp [hg0_pos.ne']
    have hH_Δ (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : ‖Δ H ζ‖ ≤ K * ‖fderiv ℝ H ζ‖ ^ 2 :=
      norm_laplacian_affine_rescale_le hr_pos isOpen_ball hG_smooth (hH_mem ζ hζ) (hG_Δ _ (hH_mem ζ hζ))
    have hE_H : ∫ ζ in ball (0 : ℂ) 1, conformalEnergyDensity H ζ ≤ εH ^ 2 := by
      have hsub_b : ball w₀ r ⊆ ball (0 : ℂ) 1 := fun η hη ↦ by
        rw [mem_ball_zero_iff]
        have h1 : ‖η‖ ≤ ‖η - w₀‖ + ‖w₀‖ := by simpa using norm_add_le (η - w₀) w₀
        have h2 : ‖η - w₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hη
        linarith [mem_closedBall_zero_iff.mp hw₀_mem]
      rw [integral_conformalEnergyDensity_rescale hr_pos (hG_smooth.differentiableOn (by norm_num) |>.mono hsub_b)]
      exact (setIntegral_mono_set hG_int_ball
        (ae_of_all _ fun _ ↦ by unfold conformalEnergyDensity; positivity)
        (Eventually.of_forall hsub_b)).trans hE_G_small
    have hbd := hCH hH_cd hH_d_le hH_Δ
    have h0_eq : ‖fderiv ℝ H 0‖ = 1 / 2 := by
      rw [hH_fd 0 (mem_ball_self one_pos), norm_smul, Real.norm_of_nonneg hr_pos.le]
      simp only [mul_zero, add_zero]
      dsimp only [r]
      field_simp [hg0_pos.ne']
    have hsqrt_le : Real.sqrt (∫ ζ in ball (0 : ℂ) 1, conformalEnergyDensity H ζ) ≤ εH :=
      (Real.sqrt_le_sqrt hE_H).trans_eq (Real.sqrt_sq hεH.le)
    rw [h0_eq] at hbd
    have hbad : (1 / 2 : ℝ) ≤ 1 / 4 :=
      hbd.trans ((mul_le_mul_of_nonneg_left hsqrt_le hCH_pos.le).trans_eq (by
        dsimp only [εH]; field_simp [hCH_pos.ne']))
    linarith
  -- Now `‖fderiv ℝ G w‖ ≤ 4` on `ball 0 (1 / 4)`.
  have hG_4 (w : ℂ) (hw : w ∈ ball (0 : ℂ) (1 / 4)) : ‖fderiv ℝ G w‖ ≤ 4 := by
    have hle : φ w ≤ 1 := (hw₀_max (ball_subset_closedBall (ball_subset_ball (by norm_num) hw))).trans hμ_le_one
    have h1 : 1 / 4 ≤ 1 / 2 - ‖w‖ := by linarith [mem_ball_zero_iff.mp hw]
    dsimp only [φ] at hle; nlinarith [norm_nonneg (fderiv ℝ G w)]
  let H2 : ℂ → E := fun ζ ↦ G ((0 : ℂ) + ((1 / 4 : ℝ) : ℂ) * ζ)
  have hH2_mem (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : (0 : ℂ) + ((1 / 4 : ℝ) : ℂ) * ζ ∈ ball (0 : ℂ) (1 / 4) := by
    rw [zero_add, mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (by norm_num)]
    linarith [mem_ball_zero_iff.mp hζ]
  have hH2_mem1 (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : (0 : ℂ) + ((1 / 4 : ℝ) : ℂ) * ζ ∈ ball (0 : ℂ) 1 :=
    ball_subset_ball (by norm_num) (hH2_mem ζ hζ)
  have hH2_cd : ContDiffOn ℝ 2 H2 (ball (0 : ℂ) 1) :=
    hG_smooth.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn hH2_mem1
  have hH2_fd (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) :
      fderiv ℝ H2 ζ = (1 / 4 : ℝ) • fderiv ℝ G ((0 : ℂ) + ((1 / 4 : ℝ) : ℂ) * ζ) :=
    fderiv_affine_rescale isOpen_ball (hG_smooth.differentiableOn (by norm_num)) (hH2_mem1 ζ hζ)
  have hH2_d_le (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : ‖fderiv ℝ H2 ζ‖ ≤ 1 := by
    rw [hH2_fd ζ hζ, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [hG_4 _ (hH2_mem ζ hζ)]
  have hH2_Δ (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : ‖Δ H2 ζ‖ ≤ K * ‖fderiv ℝ H2 ζ‖ ^ 2 :=
    norm_laplacian_affine_rescale_le (by norm_num) isOpen_ball hG_smooth (hH2_mem1 ζ hζ) (hG_Δ _ (hH2_mem1 ζ hζ))
  have hE_H2 : ∫ ζ in ball (0 : ℂ) 1, conformalEnergyDensity H2 ζ ≤ C₁ * s ^ (7 / 4 : ℝ) := by
    rw [integral_conformalEnergyDensity_rescale (by norm_num)
      (hG_smooth.differentiableOn (by norm_num) |>.mono (ball_subset_ball (by norm_num)))]
    exact (setIntegral_mono_set hG_int_ball
      (ae_of_all _ fun _ ↦ by unfold conformalEnergyDensity; positivity)
      (Eventually.of_forall (ball_subset_ball (by norm_num)))).trans hE_G
  have hbd2 := hCH hH2_cd hH2_d_le hH2_Δ
  have h0_H2 : ‖fderiv ℝ H2 0‖ = (1 / 4 : ℝ) * s * ‖fderiv ℝ F z‖ := by
    rw [hH2_fd 0 (mem_ball_self one_pos), norm_smul, Real.norm_of_nonneg (by norm_num)]
    simp only [mul_zero, add_zero]
    rw [hG_fd 0 (mem_ball_self one_pos), norm_smul, Real.norm_of_nonneg hs_pos.le]
    simp [mul_assoc]
  have hsqrt_le : Real.sqrt (∫ ζ in ball (0 : ℂ) 1, conformalEnergyDensity H2 ζ) ≤
      Real.sqrt C₁ * s ^ (7 / 8 : ℝ) := by
    calc Real.sqrt (∫ ζ in ball (0 : ℂ) 1, conformalEnergyDensity H2 ζ)
        ≤ Real.sqrt (C₁ * s ^ (7 / 4 : ℝ)) := Real.sqrt_le_sqrt hE_H2
      _ = Real.sqrt C₁ * Real.sqrt (s ^ (7 / 4 : ℝ)) := Real.sqrt_mul hC₁ _
      _ = Real.sqrt C₁ * s ^ (7 / 8 : ℝ) := by
          rw [Real.sqrt_eq_rpow (s ^ (7 / 4 : ℝ)), ← Real.rpow_mul hs_pos.le]; norm_num
  rw [h0_H2] at hbd2
  have hs_mul : ‖fderiv ℝ F z‖ ≤ 4 * CH * Real.sqrt C₁ * s ^ (-(1 / 8 : ℝ)) := by
    have h1 : s * ‖fderiv ℝ F z‖ ≤ 4 * CH * Real.sqrt C₁ * s ^ (7 / 8 : ℝ) := by
      linarith [hbd2.trans (mul_le_mul_of_nonneg_left hsqrt_le hCH_pos.le)]
    have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hs_pos.le)
    have hpow : s ^ (7 / 8 : ℝ) * s⁻¹ = s ^ (-(1 / 8 : ℝ)) := by
      rw [← Real.rpow_neg_one s, ← Real.rpow_add hs_pos]; norm_num
    calc ‖fderiv ℝ F z‖ = s * ‖fderiv ℝ F z‖ * s⁻¹ := by field_simp [hs_pos.ne']
      _ ≤ 4 * CH * Real.sqrt C₁ * s ^ (7 / 8 : ℝ) * s⁻¹ := h2
      _ = 4 * CH * Real.sqrt C₁ * s ^ (-(1 / 8 : ℝ)) := by rw [mul_assoc, hpow]
  have hs_eq : s ^ (-(1 / 8 : ℝ)) = (2 : ℝ) ^ (1 / 8 : ℝ) * ‖z‖ ^ (-(1 / 8 : ℝ)) := by
    dsimp only [s]
    rw [Real.div_rpow hz_pos.le (by norm_num), div_eq_mul_inv, mul_comm,
      ← Real.rpow_neg (by norm_num), neg_neg]
  calc ‖fderiv ℝ F z‖ ≤ 4 * CH * Real.sqrt C₁ * s ^ (-(1 / 8 : ℝ)) := hs_mul
    _ = C₂ * ‖z‖ ^ (-(1 / 8 : ℝ)) := by rw [hs_eq]; dsimp only [C₂]; ring

end HeinzDecay

/-! ## Section 5e: Hölder product and cutoff helpers for `C^{1, 1/2} → C^∞` bootstrap -/

section HolderBootstrap

private theorem integrableOn_inv_norm_ball {ρ : ℝ} (_hρ : 0 < ρ) :
    IntegrableOn (fun z : ℂ ↦ ‖z‖⁻¹) (ball (0 : ℂ) ρ) := by
  have hlint : ∫⁻ z in ball (0 : ℂ) ρ, ENNReal.ofReal (‖z‖⁻¹) < (∞ : ℝ≥0∞) := by
    have h1 := Complex.lintegral_comp_polarCoord_symm
      (fun z : ℂ ↦ (ball (0 : ℂ) ρ).indicator (fun z ↦ ENNReal.ofReal (‖z‖⁻¹)) z)
    rw [lintegral_indicator measurableSet_ball] at h1
    rw [← h1]
    have hsub : ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 • (ball (0 : ℂ) ρ).indicator (fun z ↦ ENNReal.ofReal (‖z‖⁻¹))
          (Complex.polarCoord.symm p) =
        ∫⁻ p in Ioo 0 ρ ×ˢ Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞) := by
      rw [← lintegral_indicator polarCoord.open_target.measurableSet,
        ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
      congr 1; funext ⟨r, θ⟩
      by_cases hp : (r, θ) ∈ polarCoord.target
      · rw [indicator_of_mem hp]
        by_cases hr : r < ρ
        · have hmp : (r, θ) ∈ Ioo 0 ρ ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, hr⟩, hp.2⟩
          have hmb : Complex.polarCoord.symm (r, θ) ∈ ball (0 : ℂ) ρ := by
            rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1]; exact hr
          rw [indicator_of_mem hmp, indicator_of_mem hmb, Complex.norm_polarCoord_symm,
            abs_of_pos hp.1, smul_eq_mul, ← ENNReal.ofReal_mul hp.1.le, mul_inv_cancel₀ hp.1.ne',
            ENNReal.ofReal_one]
        · have hnp : (r, θ) ∉ Ioo 0 ρ ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hr h.1.2
          have hnb : Complex.polarCoord.symm (r, θ) ∉ ball (0 : ℂ) ρ := by
            rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1]; exact hr
          rw [indicator_of_notMem hnp, indicator_of_notMem hnb, smul_zero]
      · have hnp : (r, θ) ∉ Ioo 0 ρ ×ˢ Ioo (-Real.pi) Real.pi :=
          fun h ↦ hp ⟨h.1.1, h.2⟩
        rw [indicator_of_notMem hp, indicator_of_notMem hnp]
    rw [hsub, setLIntegral_one, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨continuous_norm.measurable.inv.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (∫⁻ z in ball (0 : ℂ) ρ, ‖‖z‖⁻¹‖ₑ) = ∫⁻ z in ball (0 : ℂ) ρ, ENNReal.ofReal (‖z‖⁻¹) := by
    refine lintegral_congr fun z ↦ ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
  rwa [heq]

/-- Extend a Hölder-continuous map supported in `ball 0 r₁` (`0 < r₁ < r₂`) to a global
`HolderWith` map. -/
private theorem holderWith_of_holderOnWith_of_support_subset
    {F : Type*} [NormedAddCommGroup F] {α : ℝ≥0} {H : ℝ≥0} {r₁ r₂ : ℝ} {f : ℂ → F}
    (hα : 0 < α) (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hsupp : Function.support f ⊆ closedBall (0 : ℂ) r₁)
    (hhol : HolderOnWith H α f (closedBall (0 : ℂ) r₂)) :
    ∃ H' : ℝ≥0, HolderWith H' α f := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r₁).exists_bound_of_continuousOn
    ((hhol.continuousOn hα).mono (closedBall_subset_closedBall hr.le))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self hr₁.le))
  let H' : ℝ≥0 := max H (M / (r₂ - r₁) ^ (α : ℝ)).toNNReal
  refine ⟨H', holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)⟩
  by_cases hx : x ∈ closedBall (0 : ℂ) r₂
  · by_cases hy : y ∈ closedBall (0 : ℂ) r₂
    · calc dist (f x) (f y) ≤ H * dist x y ^ (α : ℝ) := hhol.dist_le hx hy
        _ ≤ H' * dist x y ^ (α : ℝ) := by gcongr; exact le_max_left _ _
    · by_cases hx1 : x ∈ closedBall (0 : ℂ) r₁
      · have hfy : f y = 0 := by_contra fun hne ↦ hy (closedBall_subset_closedBall hr.le (hsupp hne))
        have hd : r₂ - r₁ ≤ dist x y := by
          have h1 : r₂ < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
          have h2 : ‖x‖ ≤ r₁ := mem_closedBall_zero_iff.mp hx1
          rw [dist_eq_norm]; linarith [norm_sub_norm_le y x, norm_sub_rev x y]
        rw [hfy, dist_zero_right]
        calc ‖f x‖ ≤ M := hM x hx1
          _ = (M / (r₂ - r₁) ^ (α : ℝ)) * (r₂ - r₁) ^ (α : ℝ) := by
              field_simp [(Real.rpow_pos_of_pos (sub_pos.mpr hr) _).ne']
          _ ≤ (H' : ℝ) * dist x y ^ (α : ℝ) := by
              gcongr
              exact (Real.le_coe_toNNReal _).trans (by exact_mod_cast le_max_right H _)
      · have hfx : f x = 0 := by_contra fun hne ↦ hx1 (hsupp hne)
        have hfy : f y = 0 := by_contra fun hne ↦ hy (closedBall_subset_closedBall hr.le (hsupp hne))
        rw [hfx, hfy, dist_self]; positivity
  · by_cases hy : y ∈ closedBall (0 : ℂ) r₂
    · by_cases hy1 : y ∈ closedBall (0 : ℂ) r₁
      · have hfx : f x = 0 := by_contra fun hne ↦ hx (closedBall_subset_closedBall hr.le (hsupp hne))
        have hd : r₂ - r₁ ≤ dist x y := by
          have h1 : r₂ < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hx
          have h2 : ‖y‖ ≤ r₁ := mem_closedBall_zero_iff.mp hy1
          rw [dist_eq_norm]; linarith [norm_sub_norm_le x y]
        rw [hfx, dist_zero_left]
        calc ‖f y‖ ≤ M := hM y hy1
          _ = (M / (r₂ - r₁) ^ (α : ℝ)) * (r₂ - r₁) ^ (α : ℝ) := by
              field_simp [(Real.rpow_pos_of_pos (sub_pos.mpr hr) _).ne']
          _ ≤ (H' : ℝ) * dist x y ^ (α : ℝ) := by
              gcongr
              exact (Real.le_coe_toNNReal _).trans (by exact_mod_cast le_max_right H _)
      · have hfx : f x = 0 := by_contra fun hne ↦ hx (closedBall_subset_closedBall hr.le (hsupp hne))
        have hfy : f y = 0 := by_contra fun hne ↦ hy1 (hsupp hne)
        rw [hfx, hfy, dist_self]; positivity
    · have hfx : f x = 0 := by_contra fun hne ↦ hx (closedBall_subset_closedBall hr.le (hsupp hne))
      have hfy : f y = 0 := by_contra fun hne ↦ hy (closedBall_subset_closedBall hr.le (hsupp hne))
      rw [hfx, hfy, dist_self]; positivity

/-- On a closed ball, any `C¹` map has `1/2`-Hölder continuous values. -/
private theorem holderOnWith_half_of_contDiffOn_one
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} {R r : ℝ} (hR : 0 < R) (hRr : R < r)
    (hf : ContDiffOn ℝ 1 f (ball (0 : ℂ) r)) :
    ∃ H : ℝ≥0, HolderOnWith H (1 / 2 : ℝ≥0) f (closedBall (0 : ℂ) R) := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono (closedBall_subset_ball hRr))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (mem_closedBall_self hR.le))
  have hlip : LipschitzOnWith L.toNNReal f (closedBall (0 : ℂ) R) :=
    (convex_closedBall (0 : ℂ) R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hf.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hRr hx))).differentiableAt one_ne_zero)
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hL0]
        exact hL x hx)
  refine ⟨L.toNNReal * (2 * R).toNNReal.rpow (1 / 2 : ℝ), HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  have hd : dist x y ≤ 2 * R := by
    calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
      _ ≤ R + R := add_le_add (mem_closedBall.mp hx) (by simpa [dist_comm] using mem_closedBall.mp hy)
      _ = 2 * R := by ring
  calc dist (f x) (f y) ≤ L * dist x y := by
        simpa [Real.coe_toNNReal _ hL0] using hlip.dist_le_mul x hx y hy
    _ = L * (dist x y ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ)) := by
        congr 1; rw [← Real.rpow_add' dist_nonneg (by norm_num)]; norm_num
    _ ≤ L * ((2 * R) ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = ((L.toNNReal * (2 * R).toNNReal.rpow (1 / 2 : ℝ) : ℝ≥0) : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_mul, NNReal.rpow_eq_pow, NNReal.coe_rpow, Real.coe_toNNReal _ hL0,
          Real.coe_toNNReal _ (by linarith : 0 ≤ 2 * R)]
        push_cast; ring

private theorem contDiffOn_iteratedFDeriv_of_isOpen
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} {s : Set ℂ} (hs : IsOpen s) (k : ℕ)
    (hf : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) f s) :
    ContDiffOn ℝ 1 (iteratedFDeriv ℝ k f) s := by
  induction k generalizing F with
  | zero =>
    have he : iteratedFDeriv ℝ 0 f = (continuousMultilinearCurryFin0 ℝ ℂ F).symm ∘ f :=
      funext fun x ↦ by simp [iteratedFDeriv_zero_eq_comp]
    rw [he]
    exact (continuousMultilinearCurryFin0 ℝ ℂ F).symm.contDiff.comp_contDiffOn (hf.of_le (by norm_cast))
  | succ k ih =>
    have he : iteratedFDeriv ℝ (k + 1) f =
        (continuousMultilinearCurryRightEquiv' ℝ k ℂ F).symm ∘ iteratedFDeriv ℝ k (fderiv ℝ f) :=
      funext fun x ↦ iteratedFDeriv_succ_eq_comp_right
    rw [he]
    exact (continuousMultilinearCurryRightEquiv' ℝ k ℂ F).symm.contDiff.comp_contDiffOn
      (ih (hf.fderiv_of_isOpen hs (by norm_cast)))

/-- Induction-friendly closure of `C^{k, 1/2}(closedBall 0 R)` under continuous bilinear maps. -/
private theorem contDiffOn_and_holderOnWith_iteratedFDeriv_bilinear
    {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (k : ℕ) :
    ∀ {r R : ℝ} (_ : 0 < R) (_ : R < r) {u : ℂ → F₁} {v : ℂ → F₂},
      ContDiffOn ℝ (k : ℕ∞ω) u (ball (0 : ℂ) r) →
      ContDiffOn ℝ (k : ℕ∞ω) v (ball (0 : ℂ) r) →
      (∃ H, HolderOnWith H (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ k u) (closedBall (0 : ℂ) R)) →
      (∃ H, HolderOnWith H (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ k v) (closedBall (0 : ℂ) R)) →
      ContDiffOn ℝ (k : ℕ∞ω) (fun z ↦ B (u z) (v z)) (ball (0 : ℂ) r) ∧
      ∃ H, HolderOnWith H (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ k (fun z ↦ B (u z) (v z))) (closedBall (0 : ℂ) R) := by
  induction k generalizing F₁ F₂ F₃ with
  | zero =>
    intro r R hR _ u v hu hv ⟨Hu, hHu⟩ ⟨Hv, hHv⟩
    refine ⟨B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hu.prodMk hv), ?_⟩
    have hu_cont : ContinuousOn u (closedBall (0 : ℂ) R) :=
      ((continuousMultilinearCurryFin0 ℝ ℂ F₁).continuous.comp_continuousOn (hHu.continuousOn (by norm_num))).congr
        fun x _ ↦ by simp [continuousMultilinearCurryFin0_apply]
    have hv_cont : ContinuousOn v (closedBall (0 : ℂ) R) :=
      ((continuousMultilinearCurryFin0 ℝ ℂ F₂).continuous.comp_continuousOn (hHv.continuousOn (by norm_num))).congr
        fun x _ ↦ by simp [continuousMultilinearCurryFin0_apply]
    obtain ⟨Mu, hMu⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hu_cont
    obtain ⟨Mv, hMv⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hv_cont
    have hMu0 : 0 ≤ Mu := (norm_nonneg _).trans (hMu 0 (mem_closedBall_self hR.le))
    have hMv0 : 0 ≤ Mv := (norm_nonneg _).trans (hMv 0 (mem_closedBall_self hR.le))
    have hu_h : HolderOnWith Hu (1 / 2 : ℝ≥0) u (closedBall (0 : ℂ) R) := by
      have he : u = (continuousMultilinearCurryFin0 ℝ ℂ F₁) ∘ iteratedFDeriv ℝ 0 u :=
        funext fun x ↦ by simp [continuousMultilinearCurryFin0_apply]
      rw [he]
      exact (continuousMultilinearCurryFin0 ℝ ℂ F₁).isometry.comp_holderOnWith hHu
    have hv_h : HolderOnWith Hv (1 / 2 : ℝ≥0) v (closedBall (0 : ℂ) R) := by
      have he : v = (continuousMultilinearCurryFin0 ℝ ℂ F₂) ∘ iteratedFDeriv ℝ 0 v :=
        funext fun x ↦ by simp [continuousMultilinearCurryFin0_apply]
      rw [he]
      exact (continuousMultilinearCurryFin0 ℝ ℂ F₂).isometry.comp_holderOnWith hHv
    refine ⟨(‖B‖ * (Mv * Hu + Mu * Hv)).toNNReal, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    have hux : ‖u x‖ ≤ Mu := hMu x hx
    have hvy : ‖v y‖ ≤ Mv := hMv y hy
    have hsub : B (u x) (v x) - B (u y) (v y) = B (u x - u y) (v y) + B (u x) (v x - v y) := by
      simp [map_sub]
    have h0_eq : dist (iteratedFDeriv ℝ 0 (fun z ↦ B (u z) (v z)) x)
        (iteratedFDeriv ℝ 0 (fun z ↦ B (u z) (v z)) y) = ‖B (u x) (v x) - B (u y) (v y)‖ := by
      rw [← (continuousMultilinearCurryFin0 ℝ ℂ F₃).dist_map, dist_eq_norm]
      simp [continuousMultilinearCurryFin0_apply]
    rw [h0_eq, hsub]
    calc ‖B (u x - u y) (v y) + B (u x) (v x - v y)‖
        ≤ ‖B (u x - u y) (v y)‖ + ‖B (u x) (v x - v y)‖ := norm_add_le _ _
      _ ≤ ‖B‖ * ‖u x - u y‖ * ‖v y‖ + ‖B‖ * ‖u x‖ * ‖v x - v y‖ :=
          add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)
      _ ≤ ‖B‖ * (Hu * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ)) * Mv +
            ‖B‖ * Mu * (Hv * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ)) := by
          gcongr
          · simpa [dist_eq_norm] using hu_h.dist_le hx hy
          · simpa [dist_eq_norm] using hv_h.dist_le hx hy
      _ = (‖B‖ * (Mv * Hu + Mu * Hv)) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by ring
      _ = ((‖B‖ * (Mv * Hu + Mu * Hv)).toNNReal : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
          rw [Real.coe_toNNReal _ (by positivity)]
  | succ k ih =>
    intro r R hR hRr u v hu hv ⟨Hu, hHu⟩ ⟨Hv, hHv⟩
    have hcd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) (fun z ↦ B (u z) (v z)) (ball (0 : ℂ) r) :=
      B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hu.prodMk hv)
    refine ⟨hcd, ?_⟩
    have hDu : ContDiffOn ℝ (k : ℕ∞ω) (fderiv ℝ u) (ball (0 : ℂ) r) :=
      hu.fderiv_of_isOpen isOpen_ball (by norm_cast)
    have hDv : ContDiffOn ℝ (k : ℕ∞ω) (fderiv ℝ v) (ball (0 : ℂ) r) :=
      hv.fderiv_of_isOpen isOpen_ball (by norm_cast)
    have hu_k : ContDiffOn ℝ (k : ℕ∞ω) u (ball (0 : ℂ) r) := hu.of_le (by norm_cast; omega)
    have hv_k : ContDiffOn ℝ (k : ℕ∞ω) v (ball (0 : ℂ) r) := hv.of_le (by norm_cast; omega)
    have hHu_prev : ∃ H, HolderOnWith H (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ k u) (closedBall (0 : ℂ) R) :=
      holderOnWith_half_of_contDiffOn_one hR hRr (contDiffOn_iteratedFDeriv_of_isOpen isOpen_ball k hu)
    have hHv_prev : ∃ H, HolderOnWith H (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ k v) (closedBall (0 : ℂ) R) :=
      holderOnWith_half_of_contDiffOn_one hR hRr (contDiffOn_iteratedFDeriv_of_isOpen isOpen_ball k hv)
    have hDu_H : ∃ H, HolderOnWith H (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ k (fderiv ℝ u)) (closedBall (0 : ℂ) R) :=
      ⟨Hu, by
        have he : iteratedFDeriv ℝ k (fderiv ℝ u) =
            (continuousMultilinearCurryRightEquiv' ℝ k ℂ F₁) ∘ iteratedFDeriv ℝ (k + 1) u :=
          funext fun x ↦ by simp [iteratedFDeriv_succ_eq_comp_right]
        rw [he]
        exact (LinearIsometryEquiv.isometry _).comp_holderOnWith hHu⟩
    have hDv_H : ∃ H, HolderOnWith H (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ k (fderiv ℝ v)) (closedBall (0 : ℂ) R) :=
      ⟨Hv, by
        have he : iteratedFDeriv ℝ k (fderiv ℝ v) =
            (continuousMultilinearCurryRightEquiv' ℝ k ℂ F₂) ∘ iteratedFDeriv ℝ (k + 1) v :=
          funext fun x ↦ by simp [iteratedFDeriv_succ_eq_comp_right]
        rw [he]
        exact (LinearIsometryEquiv.isometry _).comp_holderOnWith hHv⟩
    -- Bilinear maps for `fderiv (B u v) = B₁(u, Dv) + B₂(Du, v)`.
    let B1 : F₁ →L[ℝ] (ℂ →L[ℝ] F₂) →L[ℝ] (ℂ →L[ℝ] F₃) :=
      (ContinuousLinearMap.compL ℝ ℂ F₂ F₃).comp B
    let B2 : (ℂ →L[ℝ] F₁) →L[ℝ] F₂ →L[ℝ] (ℂ →L[ℝ] F₃) :=
      LinearMap.mkContinuous₂
        (LinearMap.mk₂ ℝ (fun (L : ℂ →L[ℝ] F₁) (y : F₂) ↦ (B.flip y).comp L)
          (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
          (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp))
        ‖B‖ (fun L y ↦ by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          calc ‖B.flip y‖ * ‖L‖ ≤ (‖B‖ * ‖y‖) * ‖L‖ := by
                gcongr; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
                exact (B.le_opNorm₂ x y).trans_eq (by ring)
            _ = ‖B‖ * ‖L‖ * ‖y‖ := by ring)
    obtain ⟨_, H1, hH1⟩ := ih (B := B1) hR hRr hu_k hDv hHu_prev hDv_H
    obtain ⟨_, H2, hH2⟩ := ih (B := B2) hR hRr hDu hv_k hDu_H hHv_prev
    have hfd_eq : ∀ z ∈ ball (0 : ℂ) r,
        fderiv ℝ (fun w ↦ B (u w) (v w)) z = B1 (u z) (fderiv ℝ v z) + B2 (fderiv ℝ u z) (v z) := by
      intro z hz
      have hud : DifferentiableAt ℝ u z :=
        (hu.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_cast)
      have hvd : DifferentiableAt ℝ v z :=
        (hv.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_cast)
      have hfd := (B.isBoundedBilinearMap.hasFDerivAt (u z, v z)).comp z (hud.hasFDerivAt.prodMk hvd.hasFDerivAt)
      change fderiv ℝ ((fun p : F₁ × F₂ ↦ B p.1 p.2) ∘ fun w ↦ (u w, v w)) z = _
      rw [hfd.fderiv]
      ext w
      change B (u z) (fderiv ℝ v z w) + B (fderiv ℝ u z w) (v z) =
        B (u z) (fderiv ℝ v z w) + B (fderiv ℝ u z w) (v z)
      rfl
    have hiter_eq : ∀ z ∈ closedBall (0 : ℂ) R,
        iteratedFDeriv ℝ k (fderiv ℝ (fun w ↦ B (u w) (v w))) z =
          iteratedFDeriv ℝ k (fun w ↦ B1 (u w) (fderiv ℝ v w)) z +
          iteratedFDeriv ℝ k (fun w ↦ B2 (fderiv ℝ u w) (v w)) z := by
      intro z hz
      have hev : fderiv ℝ (fun w ↦ B (u w) (v w)) =ᶠ[𝓝 z]
          fun w ↦ B1 (u w) (fderiv ℝ v w) + B2 (fderiv ℝ u w) (v w) := by
        filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hRr hz)] with w hw
        exact hfd_eq w hw
      rw [(hev.iteratedFDeriv ℝ k).self_of_nhds]
      have h1d : ContDiffAt ℝ (k : ℕ∞ω) (fun w ↦ B1 (u w) (fderiv ℝ v w)) z :=
        (B1.isBoundedBilinearMap.contDiff.comp_contDiffOn (hu_k.prodMk hDv)).contDiffAt
          (isOpen_ball.mem_nhds (closedBall_subset_ball hRr hz))
      have h2d : ContDiffAt ℝ (k : ℕ∞ω) (fun w ↦ B2 (fderiv ℝ u w) (v w)) z :=
        (B2.isBoundedBilinearMap.contDiff.comp_contDiffOn (hDu.prodMk hv_k)).contDiffAt
          (isOpen_ball.mem_nhds (closedBall_subset_ball hRr hz))
      exact iteratedFDeriv_add_apply h1d h2d
    have hsum_H : HolderOnWith (H1 + H2) (1 / 2 : ℝ≥0)
        (iteratedFDeriv ℝ k (fderiv ℝ (fun w ↦ B (u w) (v w)))) (closedBall (0 : ℂ) R) := by
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      rw [hiter_eq x hx, hiter_eq y hy, dist_eq_norm]
      have hsplit : (iteratedFDeriv ℝ k (fun w ↦ B1 (u w) (fderiv ℝ v w)) x +
            iteratedFDeriv ℝ k (fun w ↦ B2 (fderiv ℝ u w) (v w)) x) -
          (iteratedFDeriv ℝ k (fun w ↦ B1 (u w) (fderiv ℝ v w)) y +
            iteratedFDeriv ℝ k (fun w ↦ B2 (fderiv ℝ u w) (v w)) y) =
          (iteratedFDeriv ℝ k (fun w ↦ B1 (u w) (fderiv ℝ v w)) x -
            iteratedFDeriv ℝ k (fun w ↦ B1 (u w) (fderiv ℝ v w)) y) +
          (iteratedFDeriv ℝ k (fun w ↦ B2 (fderiv ℝ u w) (v w)) x -
            iteratedFDeriv ℝ k (fun w ↦ B2 (fderiv ℝ u w) (v w)) y) := by abel
      rw [hsplit]
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ (H1 : ℝ) * dist x y ^ (1 / 2 : ℝ) + (H2 : ℝ) * dist x y ^ (1 / 2 : ℝ) :=
            add_le_add (by simpa [dist_eq_norm] using hH1.dist_le hx hy)
              (by simpa [dist_eq_norm] using hH2.dist_le hx hy)
        _ = ((H1 + H2 : ℝ≥0) : ℝ) * dist x y ^ (1 / 2 : ℝ) := by push_cast; ring
    refine ⟨H1 + H2, ?_⟩
    have he : iteratedFDeriv ℝ (k + 1) (fun w ↦ B (u w) (v w)) =
        (continuousMultilinearCurryRightEquiv' ℝ k ℂ F₃).symm ∘
          iteratedFDeriv ℝ k (fderiv ℝ (fun w ↦ B (u w) (v w))) :=
      funext fun x ↦ iteratedFDeriv_succ_eq_comp_right
    rw [he]
    exact (LinearIsometryEquiv.isometry _).comp_holderOnWith hsum_H

end HolderBootstrap

/-! ## Section 6: Main theorem (Gulliver's removable singularity theorem) -/

section MainTheorem

set_option maxHeartbeats 1600000 in
/-- **Gulliver's removable singularity theorem [G2]** for conformal self-shrinker maps across
an isolated puncture `0 ∈ ball (0 : ℂ) 1`.

If `F : ℂ → E` is continuous on `ball (0 : ℂ) 1`, smooth and conformal on
`ball (0 : ℂ) 1 \ {0}`, has finite Dirichlet energy on `ball (0 : ℂ) (3 / 4)`, and solves the
denominator-free parametrized self-shrinker equation (5) on `ball (0 : ℂ) 1 \ {0}`, then `F` is
`C^∞` on the entire unit disc `ball (0 : ℂ) 1`, and both conformality and equation (5) hold
everywhere on `ball (0 : ℂ) 1`, including at `0`. -/
public theorem gulliver_removable_puncture
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℂ → E}
    (hcont : ContinuousOn F (Metric.ball (0 : ℂ) 1))
    (hsmooth : ContDiffOn ℝ ∞ F (Metric.ball (0 : ℂ) 1 \ {0}))
    (hnorm : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ‖fderiv ℝ F z 1‖ = ‖fderiv ℝ F z I‖)
    (horth : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ⟪fderiv ℝ F z 1, fderiv ℝ F z I⟫_ℝ = 0)
    (henergy : IntegrableOn (fun z ↦ ‖fderiv ℝ F z‖ ^ 2) (Metric.ball (0 : ℂ) (3 / 4)))
    (hpde : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
      Δ F z + (1 / 2 : ℝ) • (‖fderiv ℝ F z 1‖ ^ 2 • F z -
        ⟪F z, fderiv ℝ F z 1⟫_ℝ • fderiv ℝ F z 1 -
        ⟪F z, fderiv ℝ F z I⟫_ℝ • fderiv ℝ F z I) = 0) :
    ContDiffOn ℝ ∞ F (Metric.ball (0 : ℂ) 1) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖fderiv ℝ F z 1‖ = ‖fderiv ℝ F z I‖ ∧
      ⟪fderiv ℝ F z 1, fderiv ℝ F z I⟫_ℝ = 0) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      Δ F z + (1 / 2 : ℝ) • (‖fderiv ℝ F z 1‖ ^ 2 • F z -
        ⟪F z, fderiv ℝ F z 1⟫_ℝ • fderiv ℝ F z 1 -
        ⟪F z, fderiv ℝ F z I⟫_ℝ • fderiv ℝ F z I) = 0) := by
  -- Step 1: Bound `‖F z‖ ≤ M` on `closedBall 0 (3/4)`, and deduce `Δ F = shrinkerRHS F` is in `L¹`.
  have hcb_sub : closedBall (0 : ℂ) (3 / 4) ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (3 / 4)).exists_bound_of_continuousOn
    (hcont.mono hcb_sub)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self (by norm_num)))
  have hpde_eq : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, Δ F z = shrinkerRHS F z := by
    intro z hz
    have h := hpde z hz
    rw [shrinkerRHS, neg_smul]
    exact eq_neg_of_add_eq_zero_left h
  have hΔ_bound : ∀ z ∈ ball (0 : ℂ) (3 / 4) \ {0},
      ‖Δ F z‖ ≤ (M / 2) * ‖fderiv ℝ F z‖ ^ 2 := by
    intro z hz
    have hz1 : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨hcb_sub (ball_subset_closedBall hz.1), hz.2⟩
    rw [hpde_eq z hz1]
    refine (norm_shrinkerRHS_le_of_conformal (hnorm z hz1) (horth z hz1)).trans ?_
    gcongr
    exact hM z (ball_subset_closedBall hz.1)
  -- Step 2: Orthonormal basis coordinates `F_j(z) = ⟪b j, F z⟫_ℝ`.
  let d := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let Fj : Fin d → ℂ → ℝ := fun j z ↦ ⟪b j, F z⟫_ℝ
  have hFj_cont (j : Fin d) : ContinuousOn (Fj j) (ball (0 : ℂ) 1) :=
    (continuous_const.inner continuous_id).comp_continuousOn hcont
  have hFj_smooth (j : Fin d) : ContDiffOn ℝ ∞ (Fj j) (ball (0 : ℂ) 1 \ {0}) :=
    (innerSL ℝ (b j)).contDiff.comp_contDiffOn hsmooth
  -- Step 3: Weak first derivative across `{0}` via `TauCeti.hasWeakFDerivOn_of_hasFDerivAt_off_countable`.
  have hF_weak : TauCeti.HasWeakFDerivOn volume ⟨ball (0 : ℂ) (3 / 4), isOpen_ball⟩ F (fderiv ℝ F) := by
    refine TauCeti.hasWeakFDerivOn_of_hasFDerivAt_off_countable (s := {0}) (countable_singleton 0)
      (hcont.mono (ball_subset_closedBall.trans hcb_sub)) ?_ fun z hz ↦ ?_
    · have hint : IntegrableOn (fderiv ℝ F) (ball (0 : ℂ) (3 / 4)) := by
        have hsq := henergy
        have hle : IntegrableOn (fun z ↦ (1 : ℝ) + ‖fderiv ℝ F z‖ ^ 2) (ball (0 : ℂ) (3 / 4)) :=
          (integrableOn_const (hs := measure_ball_lt_top.ne)).add hsq
        exact hle.mono' (measurable_fderiv ℝ F).aestronglyMeasurable (ae_of_all _ fun z ↦ by
          nlinarith [sq_nonneg (‖fderiv ℝ F z‖ - 1)])
      exact hint.locallyIntegrableOn
    · have hz1 : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨hcb_sub (ball_subset_closedBall hz.1), hz.2⟩
      exact ((hsmooth.contDiffAt (((isOpen_ball.inter isClosed_singleton.isOpen_compl)).mem_nhds hz1)).differentiableAt
        (by simp)).hasFDerivAt
  -- Step 4: Morrey energy decay `D_{z₀}(ρ) ≤ C₁ * ρ ^ (7 / 4)` on `closedBall 0 (1 / 2)`.
  have hdecay : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 / 4 ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ z₀ ∈ closedBall (0 : ℂ) (1 / 2), ∀ ρ ∈ Ioc 0 ρ₀,
        ∫ z in ball z₀ ρ, conformalEnergyDensity F z ≤ C₁ * ρ ^ (7 / 4 : ℝ) := by
    let ε_uc : ℝ := 1 / (4 * (M + 1))
    have hε_uc : 0 < ε_uc := by positivity
    have hunif := (isCompact_closedBall (0 : ℂ) (3 / 4)).uniformContinuousOn_of_continuous (hcont.mono hcb_sub)
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hunif ε_uc hε_uc
    let ρ₀ : ℝ := min (δ / 2) (1 / 8)
    have hρ₀ : 0 < ρ₀ := lt_min (half_pos hδ) (by norm_num)
    have hρ₀_le : ρ₀ ≤ 1 / 8 := min_le_right _ _
    let D_max : ℝ := ∫ z in ball (0 : ℂ) (3 / 4), conformalEnergyDensity F z
    have hD_max0 : 0 ≤ D_max := integral_nonneg fun z ↦ by unfold conformalEnergyDensity; positivity
    refine ⟨ρ₀, hρ₀, by linarith, D_max / ρ₀ ^ (7 / 4 : ℝ), by positivity, fun z₀ hz₀ ρ hρ ↦ ?_⟩
    have hcb_z₀ : closedBall z₀ ρ₀ ⊆ ball (0 : ℂ) (3 / 4) := by
      intro w hw
      rw [mem_ball, dist_zero_right]
      have h1 : ‖w - z₀‖ ≤ ρ₀ := by simpa [mem_closedBall, dist_eq_norm] using hw
      have h2 : ‖z₀‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_zero_right] using hz₀
      linarith [norm_sub_norm_le w z₀, hρ₀_le]
    -- Defer the differential inequality `7/8 D(r) ≤ (r/2) D'(r)` via `energy_planarPoissonIntegral_le`
    -- and `integral_grad_inner_eq_neg_integral_mul_laplacian_of_punctured`.
    have hD_int : IntegrableOn (conformalEnergyDensity F) (ball z₀ ρ₀) := by
      have heq : EqOn (conformalEnergyDensity F) (fun z ↦ 2 * ‖fderiv ℝ F z‖ ^ 2)
          (ball z₀ ρ₀ \ {0}) := fun z hz ↦
        conformalEnergyDensity_eq_two_mul_norm_sq
          (hnorm z ⟨hcb_sub (ball_subset_closedBall (hcb_z₀ (ball_subset_closedBall hz.1))), hz.2⟩)
          (horth z ⟨hcb_sub (ball_subset_closedBall (hcb_z₀ (ball_subset_closedBall hz.1))), hz.2⟩)
      have hae : conformalEnergyDensity F =ᵐ[volume.restrict (ball z₀ ρ₀)]
          fun z ↦ 2 * ‖fderiv ℝ F z‖ ^ 2 := by
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (show ∀ᵐ z : ℂ, z ≠ 0 by rw [ae_iff]; simp)] with z hz hz0
        exact heq ⟨hz, hz0⟩
      exact ((henergy.mono_set (ball_subset_closedBall.trans hcb_z₀)).const_mul 2).congr hae.symm
    let D : ℝ → ℝ := fun r ↦ ∫ z in ball z₀ r, conformalEnergyDensity F z
    have hD_le_max : D ρ₀ ≤ D_max := by
      refine setIntegral_mono_set ?_ (ae_of_all _ fun z ↦ by unfold conformalEnergyDensity; positivity)
        (Eventually.of_forall fun z hz ↦ hcb_z₀ (ball_subset_closedBall hz))
      have hae : conformalEnergyDensity F =ᵐ[volume.restrict (ball (0 : ℂ) (3 / 4))]
          fun z ↦ 2 * ‖fderiv ℝ F z‖ ^ 2 := by
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (show ∀ᵐ z : ℂ, z ≠ 0 by rw [ae_iff]; simp)] with z hz hz0
        exact conformalEnergyDensity_eq_two_mul_norm_sq
          (hnorm z ⟨hcb_sub (ball_subset_closedBall hz), hz0⟩)
          (horth z ⟨hcb_sub (ball_subset_closedBall hz), hz0⟩)
      exact (henergy.const_mul 2).congr hae.symm
    have hosc : ∀ w ∈ closedBall z₀ ρ₀, ‖F w - F z₀‖ ≤ ε_uc := by
      intro w hw
      have hdist : dist w z₀ < δ := by
        have : dist w z₀ ≤ ρ₀ := mem_closedBall.mp hw
        linarith [min_le_left (δ / 2) (1 / 8)]
      rw [← dist_eq_norm]
      exact (hδ_uc w (ball_subset_closedBall (hcb_z₀ hw)) z₀
        (ball_subset_closedBall (hcb_z₀ (mem_closedBall_self hρ₀.le))) hdist).le
    have hdiff_ineq : ∀ r ∈ Ioo 0 ρ₀, (0 : ℂ) ∉ sphere z₀ r →
        (7 / 8 : ℝ) * D r ≤
          (r / 2) * (r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            conformalEnergyDensity F (circleMap z₀ r θ)) := by
      intro r hr h0r
      have hFj_c3 (j : Fin d) : ContDiff ℝ 3 (fun θ : ℝ ↦ Fj j (circleMap z₀ r θ)) := by
        refine (hFj_smooth j).of_le (by simp) |>.comp_contDiff
          (contDiff_const.add (contDiff_const.mul (Complex.contDiff_exp.comp
            (Complex.ofRealCLM.contDiff.mul contDiff_const)))) fun θ ↦ ?_
        have hmem : circleMap z₀ r θ ∈ sphere z₀ r := by
          simp [norm_circleMap_zero, abs_of_pos hr.1]
        exact ⟨hcb_sub (ball_subset_closedBall (hcb_z₀ (closedBall_subset_closedBall hr.2.le (sphere_subset_closedBall hmem)))),
          fun h ↦ h0r (h ▸ hmem)⟩
      let Hj : Fin d → ℂ → ℝ := fun j w ↦ (poissonHolSeries (Fj j) z₀ r w).re
      let H : ℂ → E := fun w ↦ ∑ j : Fin d, Hj j w • b j
      have hHj_eq_pi (j : Fin d) {w : ℂ} (hw : w ∈ ball z₀ r) :
          Hj j w = TauCeti.planarPoissonIntegral (Fj j) z₀ r w :=
        re_poissonHolSeries_eq_planarPoissonIntegral hr.1 (hFj_c3 j) hw
      have hHj_cont (j : Fin d) : ContinuousOn (Hj j) (closedBall z₀ r) :=
        Complex.continuous_re.comp_continuousOn (continuousOn_poissonHolSeries_and_re_eq hr.1 (hFj_c3 j)).1
      have hHj_sph (j : Fin d) {w : ℂ} (hw : w ∈ sphere z₀ r) : Hj j w = Fj j w :=
        (continuousOn_poissonHolSeries_and_re_eq hr.1 (hFj_c3 j)).2 w hw
      have hHj_harm (j : Fin d) : HarmonicOnNhd (Hj j) (ball z₀ r) := by
        have hcirc : CircleIntegrable (Fj j) z₀ r :=
          ((hFj_cont j).mono (sphere_subset_closedBall.trans
            ((closedBall_subset_closedBall hr.2.le).trans
              (hcb_z₀.trans (ball_subset_closedBall.trans hcb_sub))))).circleIntegrable hr.1.le
        have hpi := (TauCeti.harmonicOnNhd_planarPoissonIntegral hcirc).mono fun w hw ↦ by
          rw [mem_compl_iff, mem_sphere_iff_norm, abs_of_pos hr.1]
          exact (mem_ball_iff_norm.mp hw).ne
        intro w hw
        have hev : Hj j =ᶠ[𝓝 w] TauCeti.planarPoissonIntegral (Fj j) z₀ r := by
          filter_upwards [isOpen_ball.mem_nhds hw] with ζ hζ
          exact hHj_eq_pi j hζ
        exact (harmonicAt_congr_nhds hev).2 (hpi w hw)
      have hHj_grad_le (j : Fin d) : ∃ Bh : ℝ, 0 ≤ Bh ∧
          ∀ w ∈ ball z₀ r, ‖fderiv ℝ (Hj j) w‖ ≤ Bh := by
        obtain ⟨Bh, hBh0, hBh⟩ := norm_poissonHolDerivSeries_le hr.1 (hFj_c3 j)
        refine ⟨Bh, hBh0, fun w hw ↦ ?_⟩
        have hd := Complex.reCLM.hasFDerivAt.comp w
          ((hasDerivAt_poissonHolSeries hr.1 (hFj_c3 j) hw).hasFDerivAt.restrictScalars ℝ)
        have hfd : fderiv ℝ (Hj j) w = _ := hd.fderiv
        rw [hfd]
        refine ContinuousLinearMap.opNorm_le_bound _ hBh0 fun v ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
          Real.norm_eq_abs]
        have heq_mul : ((ContinuousLinearMap.restrictScalars ℝ
            (ContinuousLinearMap.toSpanSingleton ℂ (poissonHolDerivSeries (Fj j) z₀ r w))) v) =
            poissonHolDerivSeries (Fj j) z₀ r w * v := by
          change v • poissonHolDerivSeries (Fj j) z₀ r w = _
          rw [smul_eq_mul, mul_comm]
        rw [heq_mul]
        calc |(poissonHolDerivSeries (Fj j) z₀ r w * v).re|
            ≤ ‖poissonHolDerivSeries (Fj j) z₀ r w * v‖ := Complex.abs_re_le_norm _
          _ = ‖poissonHolDerivSeries (Fj j) z₀ r w‖ * ‖v‖ := norm_mul _ _
          _ ≤ Bh * ‖v‖ := by gcongr; exact hBh w (ball_subset_closedBall hw)
      -- Maximum principle: `‖H w - F z₀‖ ≤ ε_uc` on `ball z₀ r`.
      have hH_osc : ∀ w ∈ ball z₀ r, ‖H w - F z₀‖ ≤ ε_uc := by
        intro w hw
        by_cases h0 : H w - F z₀ = 0
        · rw [h0, norm_zero]; exact hε_uc.le
        · let v : E := ‖H w - F z₀‖⁻¹ • (H w - F z₀)
          have hv_norm : ‖v‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
          have hv_eq : ‖H w - F z₀‖ = ⟪v, H w - F z₀⟫_ℝ := by
            simp [v, real_inner_smul_left, sq]
            field_simp [norm_ne_zero_iff.mpr h0]
          have hw_abs : w ∈ ball z₀ |r| := by rwa [abs_of_pos hr.1]
          have hK := continuousOn_poissonKernel (c := z₀) (Set.disjoint_right.mp sphere_disjoint_ball hw_abs)
          have hcirc (j : Fin d) : CircleIntegrable (Fj j) z₀ r :=
            ((hFj_cont j).mono (sphere_subset_closedBall.trans
              ((closedBall_subset_closedBall hr.2.le).trans
                (hcb_z₀.trans (ball_subset_closedBall.trans hcb_sub))))).circleIntegrable hr.1.le
          have hlin : ⟪v, H w - F z₀⟫_ℝ =
              TauCeti.planarPoissonIntegral (fun z ↦ ⟪v, F z - F z₀⟫_ℝ) z₀ r w := by
            have hsum_v : ⟪v, H w⟫_ℝ =
                ∑ j : Fin d, ⟪v, b j⟫_ℝ * TauCeti.planarPoissonIntegral (Fj j) z₀ r w := by
              simp only [H, inner_sum, real_inner_smul_right]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hHj_eq_pi j hw, mul_comm]
            have hconst_p : ⟪v, F z₀⟫_ℝ =
                TauCeti.planarPoissonIntegral (fun _ : ℂ ↦ ⟪v, F z₀⟫_ℝ) z₀ r w :=
              (TauCeti.planarPoissonIntegral_const hw_abs _).symm
            rw [inner_sub_right, hsum_v, hconst_p, TauCeti.planarPoissonIntegral_def,
              TauCeti.planarPoissonIntegral_def]
            have hci_j (j : Fin d) : CircleIntegrable (fun z ↦ ⟪v, b j⟫_ℝ * (poissonKernel z₀ w z * Fj j z)) z₀ r :=
              ((hcirc j).continuousOn_smul hK).const_mul ⟪v, b j⟫_ℝ
            have hsum_avg : ∑ j : Fin d, ⟪v, b j⟫_ℝ * TauCeti.planarPoissonIntegral (Fj j) z₀ r w =
                circleAverage (fun z ↦ poissonKernel z₀ w z * ⟪v, F z⟫_ℝ) z₀ r := by
              have hstep_j (j : Fin d) : ⟪v, b j⟫_ℝ * TauCeti.planarPoissonIntegral (Fj j) z₀ r w =
                  circleAverage (fun z ↦ ⟪v, b j⟫_ℝ * (poissonKernel z₀ w z * Fj j z)) z₀ r := by
                rw [TauCeti.planarPoissonIntegral_def, ← smul_eq_mul, ← circleAverage_smul]; rfl
              simp_rw [hstep_j, ← circleAverage_sum (fun j _ ↦ hci_j j)]
              congr 1; funext z
              have hFz : F z = ∑ j : Fin d, Fj j z • b j := (b.sum_repr' (F z)).symm
              conv_rhs => rw [hFz, inner_sum]
              simp only [Finset.sum_apply, Finset.mul_sum, real_inner_smul_right]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hsum_avg, ← circleAverage_sub]
            · congr 1; funext z; simp [Pi.mul_apply, inner_sub_right, mul_sub]
            · have : ContinuousOn (fun z ↦ ⟪v, F z⟫_ℝ) (sphere z₀ r) :=
                (continuous_const.inner continuous_id).comp_continuousOn
                  (hcont.mono (sphere_subset_closedBall.trans
                    ((closedBall_subset_closedBall hr.2.le).trans
                      (hcb_z₀.trans (ball_subset_closedBall.trans hcb_sub)))))
              exact (this.circleIntegrable hr.1.le).continuousOn_smul hK
            · exact (continuousOn_const.circleIntegrable hr.1.le).continuousOn_smul hK
          rw [hv_eq, hlin]
          calc TauCeti.planarPoissonIntegral (fun z ↦ ⟪v, F z - F z₀⟫_ℝ) z₀ r w
              ≤ TauCeti.planarPoissonIntegral (fun _ : ℂ ↦ ε_uc) z₀ r w := by
                refine TauCeti.planarPoissonIntegral_mono ?_ (continuousOn_const.circleIntegrable hr.1.le) hw_abs fun z hz ↦ ?_
                · have : ContinuousOn (fun z ↦ ⟪v, F z - F z₀⟫_ℝ) (sphere z₀ r) :=
                    (continuous_const.inner (continuous_id.sub continuous_const)).comp_continuousOn
                      (hcont.mono (sphere_subset_closedBall.trans
                        ((closedBall_subset_closedBall hr.2.le).trans
                          (hcb_z₀.trans (ball_subset_closedBall.trans hcb_sub)))))
                  exact this.circleIntegrable hr.1.le
                · rw [abs_of_pos hr.1] at hz
                  calc ⟪v, F z - F z₀⟫_ℝ ≤ ‖v‖ * ‖F z - F z₀‖ := real_inner_le_norm _ _
                    _ = ‖F z - F z₀‖ := by rw [hv_norm, one_mul]
                    _ ≤ ε_uc := hosc z (closedBall_subset_closedBall hr.2.le (sphere_subset_closedBall hz))
            _ = ε_uc := TauCeti.planarPoissonIntegral_const hw_abs ε_uc
      -- By Parseval, `E(H) ≤ (r/2) * (r * ∫_0^{2π} conformalEnergyDensity F (circleMap z₀ r θ))`.
      have hH_en : ∑ j : Fin d, ∫ z in ball z₀ r,
          (fderiv ℝ (Hj j) z 1 ^ 2 + fderiv ℝ (Hj j) z I ^ 2) ≤
          (r / 2) * (r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            conformalEnergyDensity F (circleMap z₀ r θ)) := by
        have hsum_le : ∑ j : Fin d, ∫ z in ball z₀ r,
            (fderiv ℝ (Hj j) z 1 ^ 2 + fderiv ℝ (Hj j) z I ^ 2) ≤
            ∑ j : Fin d, ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (deriv (fun t : ℝ ↦ Fj j (circleMap z₀ r t)) θ) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have heq_j : ∫ z in ball z₀ r, (fderiv ℝ (Hj j) z 1 ^ 2 + fderiv ℝ (Hj j) z I ^ 2) =
              ∫ z in ball z₀ r, (fderiv ℝ (TauCeti.planarPoissonIntegral (Fj j) z₀ r) z 1 ^ 2 +
                fderiv ℝ (TauCeti.planarPoissonIntegral (Fj j) z₀ r) z I ^ 2) :=
            setIntegral_congr_fun measurableSet_ball fun z hz ↦ by
              have hev : Hj j =ᶠ[𝓝 z] TauCeti.planarPoissonIntegral (Fj j) z₀ r := by
                filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ; exact hHj_eq_pi j hζ
              rw [hev.fderiv_eq]
          rw [heq_j]
          exact energy_planarPoissonIntegral_le hr.1 (hFj_c3 j)
        refine hsum_le.trans ?_
        have hswap_sum : ∑ j : Fin d, ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (deriv (fun t : ℝ ↦ Fj j (circleMap z₀ r t)) θ) ^ 2 =
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ∑ j : Fin d, (deriv (fun t : ℝ ↦ Fj j (circleMap z₀ r t)) θ) ^ 2 := by
          simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
          exact (integral_finsetSum Finset.univ fun j _ ↦
            (((hFj_c3 j).continuous_deriv (by norm_num)).pow 2).integrableOn_Ioc).symm
        rw [hswap_sum]
        have hpt (θ : ℝ) : ∑ j : Fin d, (deriv (fun t : ℝ ↦ Fj j (circleMap z₀ r t)) θ) ^ 2 =
            (r ^ 2 / 2) * conformalEnergyDensity F (circleMap z₀ r θ) := by
          let z := circleMap z₀ r θ
          have hz_sph : z ∈ sphere z₀ r := by
            simp [z, norm_circleMap_zero, abs_of_pos hr.1]
          have hz1 : z ∈ ball (0 : ℂ) 1 \ {0} :=
            ⟨hcb_sub (ball_subset_closedBall (hcb_z₀ (closedBall_subset_closedBall hr.2.le (sphere_subset_closedBall hz_sph)))),
              fun h ↦ h0r (h ▸ hz_sph)⟩
          have hFd : DifferentiableAt ℝ F z :=
            (hsmooth.contDiffAt (((isOpen_ball.inter isClosed_singleton.isOpen_compl)).mem_nhds hz1)).differentiableAt (by simp)
          have hcm_d : HasDerivAt (circleMap z₀ r) (r * Complex.exp (θ * I) * I) θ := by
            simpa [deriv_circleMap, circleMap] using hasDerivAt_circleMap z₀ r θ
          have hdj (j : Fin d) : deriv (fun t : ℝ ↦ Fj j (circleMap z₀ r t)) θ =
              ⟪b j, fderiv ℝ F z (r * Complex.exp (θ * I) * I)⟫_ℝ := by
            have := ((innerSL ℝ (b j)).hasFDerivAt.comp z hFd.hasFDerivAt).comp_hasDerivAt θ hcm_d
            change deriv ((innerSL ℝ (b j) ∘ F) ∘ circleMap z₀ r) θ = _
            exact this.deriv
          simp_rw [hdj]
          have hparse : ∑ j : Fin d, ⟪b j, fderiv ℝ F z (r * Complex.exp (θ * I) * I)⟫_ℝ ^ 2 =
              ‖fderiv ℝ F z (r * Complex.exp (θ * I) * I)‖ ^ 2 := by
            simpa [Real.norm_eq_abs, sq_abs] using b.sum_sq_inner_right (fderiv ℝ F z (r * Complex.exp (θ * I) * I))
          rw [hparse]
          have hconf : ‖fderiv ℝ F z (r * Complex.exp (θ * I) * I)‖ =
              ‖fderiv ℝ F z‖ * r := by
            have hclm := norm_clm_eq_norm_one_of_conformal (hnorm z hz1) (horth z hz1)
            have hv : (r : ℂ) * Complex.exp (θ * I) * I =
                (-r * Real.sin θ) • (1 : ℂ) + (r * Real.cos θ) • I := by
              apply Complex.ext <;> simp [Complex.exp_mul_I]
            have hsq : ‖fderiv ℝ F z (r * Complex.exp (θ * I) * I)‖ ^ 2 =
                (‖fderiv ℝ F z 1‖ * r) ^ 2 := by
              rw [hv, map_add, map_smul, map_smul, norm_add_sq_real, norm_smul, norm_smul,
                real_inner_smul_left, real_inner_smul_right, horth z hz1,
                mul_zero, mul_zero, mul_zero, add_zero, ← hnorm z hz1,
                Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
              nlinarith [Real.sin_sq_add_cos_sq θ]
            rw [hclm]
            exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hr.1.le)).mp hsq
          rw [hconf, conformalEnergyDensity_eq_two_mul_norm_sq (hnorm z hz1) (horth z hz1)]
          ring
        rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ, intervalIntegral.integral_const_mul]
        exact le_of_eq (by ring)
      -- Radial derivative bound on a thin outer annulus `{s₀ < ‖w - z₀‖ < r}` avoiding `0`.
      have hFj_bd_ann (j : Fin d) : ∃ s₀ ∈ Ioo 0 r, ∃ B : ℝ, ∀ s ∈ Ioo s₀ r, ∀ θ : ℝ,
          |fderiv ℝ (Fj j) (circleMap z₀ s θ) (Complex.exp (θ * I))| ≤ B := by
        have hne0 : ‖(0 : ℂ) - z₀‖ ≠ r := fun heq ↦ h0r (by rwa [mem_sphere, dist_eq_norm])
        let s₀ : ℝ := if ‖(0 : ℂ) - z₀‖ < r then (‖(0 : ℂ) - z₀‖ + r) / 2 else r / 2
        have hs₀_mem : s₀ ∈ Ioo 0 r := by
          dsimp only [s₀]; split_ifs with hlt
          · exact ⟨by linarith [norm_nonneg ((0 : ℂ) - z₀), hr.1], by linarith⟩
          · exact ⟨half_pos hr.1, half_lt_self hr.1⟩
        let A : Set ℂ := closedBall z₀ r \ ball z₀ s₀
        have hA_cpt : IsCompact A := (isCompact_closedBall z₀ r).diff isOpen_ball
        have hA_sub : A ⊆ ball (0 : ℂ) 1 \ {0} := by
          intro w hw
          refine ⟨hcb_sub (ball_subset_closedBall (hcb_z₀ (closedBall_subset_closedBall hr.2.le hw.1))), ?_⟩
          intro h0; subst h0
          have hge : s₀ ≤ ‖(0 : ℂ) - z₀‖ := not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hw.2)
          have hle : ‖(0 : ℂ) - z₀‖ ≤ r := mem_closedBall_iff_norm.mp hw.1
          dsimp only [s₀] at hge
          split_ifs at hge with hlt
          · linarith
          · exact hne0 (le_antisymm hle (not_lt.mp hlt))
        obtain ⟨B, hB⟩ := hA_cpt.exists_bound_of_continuousOn
          (((hFj_smooth j).continuousOn_fderiv_of_isOpen ((isOpen_ball.inter isClosed_singleton.isOpen_compl)) (by simp)).mono hA_sub)
        refine ⟨s₀, hs₀_mem, B, fun s hs θ ↦ ?_⟩
        have hmemA : circleMap z₀ s θ ∈ A := by
          refine ⟨?_, ?_⟩
          · simp [mem_closedBall, dist_eq_norm, norm_circleMap_zero, abs_of_pos (hs₀_mem.1.trans hs.1), hs.2.le]
          · simp [mem_ball, dist_eq_norm, norm_circleMap_zero, abs_of_pos (hs₀_mem.1.trans hs.1), hs.1.le]
        calc |fderiv ℝ (Fj j) (circleMap z₀ s θ) (Complex.exp (θ * I))|
            ≤ ‖fderiv ℝ (Fj j) (circleMap z₀ s θ)‖ * ‖Complex.exp (θ * I)‖ :=
              (fderiv ℝ (Fj j) _).le_opNorm _
          _ ≤ B * 1 := by simp [hB _ hmemA]
          _ = B := mul_one _
      have hFj_grad_int (j : Fin d) : IntegrableOn (fun w ↦ ‖fderiv ℝ (Fj j) w‖ ^ 2) (ball z₀ r) := by
        refine (henergy.mono_set ((ball_subset_ball hr.2.le).trans (ball_subset_closedBall.trans hcb_z₀))).mono'
          ((measurable_fderiv ℝ (Fj j)).aestronglyMeasurable.norm.pow 2) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (show ∀ᵐ w : ℂ, w ≠ 0 by rw [ae_iff]; simp)] with w hw hw0
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hFd : DifferentiableAt ℝ F w :=
          (hsmooth.contDiffAt (((isOpen_ball.inter isClosed_singleton.isOpen_compl)).mem_nhds
            ⟨hcb_sub (ball_subset_closedBall (hcb_z₀ (closedBall_subset_closedBall hr.2.le (ball_subset_closedBall hw)))), hw0⟩)).differentiableAt (by simp)
        have hfd := ((innerSL ℝ (b j)).hasFDerivAt.comp w hFd.hasFDerivAt).fderiv
        change ‖fderiv ℝ (innerSL ℝ (b j) ∘ F) w‖ ^ 2 ≤ _
        rw [hfd]
        have hle : ‖(innerSL ℝ (b j)).comp (fderiv ℝ F w)‖ ≤ ‖fderiv ℝ F w‖ := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          calc ‖innerSL ℝ (b j)‖ * ‖fderiv ℝ F w‖ ≤ 1 * ‖fderiv ℝ F w‖ := by
                gcongr; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
                simpa [innerSL_apply_apply, b.orthonormal.1 j] using abs_real_inner_le_norm (b j) v
            _ = ‖fderiv ℝ F w‖ := one_mul _
        nlinarith [norm_nonneg ((innerSL ℝ (b j)).comp (fderiv ℝ F w)), norm_nonneg (fderiv ℝ F w)]
      have hHj_grad_int (j : Fin d) : IntegrableOn (fun w ↦ ‖fderiv ℝ (Hj j) w‖ ^ 2) (ball z₀ r) := by
        obtain ⟨Bh, _, hBh⟩ := hHj_grad_le j
        exact ((integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).const_mul (Bh ^ 2)).mono'
          ((measurable_fderiv ℝ (Hj j)).aestronglyMeasurable.norm.pow 2)
          (ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), mul_one]
            exact pow_le_pow_left₀ (norm_nonneg _) (hBh w hw) 2)
      have hsub_grad_int (j : Fin d) :
          IntegrableOn (fun w ↦ ‖fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w‖ ^ 2) (ball z₀ r) := by
        refine (((hFj_grad_int j).add (hHj_grad_int j)).const_mul 2).mono'
          ((measurable_fderiv ℝ _).aestronglyMeasurable.norm.pow 2) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (show ∀ᵐ w : ℂ, w ≠ 0 by rw [ae_iff]; simp)] with w hw hw0
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hFd : DifferentiableAt ℝ (Fj j) w :=
          ((hFj_smooth j).contDiffAt (((isOpen_ball.inter isClosed_singleton.isOpen_compl)).mem_nhds
            ⟨hcb_sub (ball_subset_closedBall (hcb_z₀ (closedBall_subset_closedBall hr.2.le (ball_subset_closedBall hw)))), hw0⟩)).differentiableAt (by simp)
        have hHd : DifferentiableAt ℝ (Hj j) w :=
          ((hHj_harm j).contDiffOn.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
        have hfd := (hFd.hasFDerivAt.sub hHd.hasFDerivAt).fderiv
        change ‖fderiv ℝ (Fj j - Hj j) w‖ ^ 2 ≤ 2 * (‖fderiv ℝ (Fj j) w‖ ^ 2 + ‖fderiv ℝ (Hj j) w‖ ^ 2)
        rw [hfd]
        have htr := norm_sub_le (fderiv ℝ (Fj j) w) (fderiv ℝ (Hj j) w)
        nlinarith [sq_nonneg (‖fderiv ℝ (Fj j) w‖ - ‖fderiv ℝ (Hj j) w‖),
          norm_nonneg (fderiv ℝ (Fj j) w - fderiv ℝ (Hj j) w)]
      have hFj_lap_int (j : Fin d) : IntegrableOn (fun w ↦ ‖Δ (Fj j) w‖) (ball z₀ r) := by
        have hsm : ContDiffOn ℝ 2 (Fj j) (ball z₀ r \ {0}) :=
          ((hFj_smooth j).mono (t := ball z₀ r \ {0}) fun w hw ↦
            ⟨hcb_sub (ball_subset_closedBall (hcb_z₀ (closedBall_subset_closedBall hr.2.le (ball_subset_closedBall hw.1)))), hw.2⟩).of_le (by simp)
        have hc := hsm.continuousOn_laplacian (isOpen_ball.inter isClosed_singleton.isOpen_compl)
        have hae := hc.aestronglyMeasurable (μ := volume) (measurableSet_ball.diff (measurableSet_singleton 0))
        rw [Measure.restrict_congr_set (show (ball z₀ r \ {0} : Set ℂ) =ᵐ[volume] ball z₀ r by
          rw [Filter.eventuallyEqSet_iff]; filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with w hw
          simp [by simpa using hw])] at hae
        refine ((henergy.mono_set ((ball_subset_ball hr.2.le).trans (ball_subset_closedBall.trans hcb_z₀))).const_mul (M / 2)).mono'
          hae.norm ?_
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (show ∀ᵐ w : ℂ, w ≠ 0 by rw [ae_iff]; simp)] with w hw hw0
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hw34 : w ∈ ball (0 : ℂ) (3 / 4) \ {0} :=
          ⟨hcb_z₀ (closedBall_subset_closedBall hr.2.le (ball_subset_closedBall hw)), hw0⟩
        have hlap : Δ (Fj j) w = ⟪b j, Δ F w⟫_ℝ :=
          laplacian_innerSL_comp (b j) (hsmooth.contDiffAt (((isOpen_ball.inter isClosed_singleton.isOpen_compl)).mem_nhds
            ⟨hcb_sub (ball_subset_closedBall hw34.1), hw0⟩) |>.of_le (by simp))
        have hle : |Δ (Fj j) w| ≤ ‖Δ F w‖ := by
          rw [hlap]; calc |⟪b j, Δ F w⟫_ℝ| ≤ ‖b j‖ * ‖Δ F w‖ := abs_real_inner_le_norm _ _
            _ = ‖Δ F w‖ := by rw [b.orthonormal.1 j, one_mul]
        exact hle.trans (hΔ_bound w hw34)
      have horth_j (j : Fin d) :
          ∫ w in ball z₀ r,
            (fderiv ℝ (Hj j) w 1 * fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w 1 +
              fderiv ℝ (Hj j) w I * fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w I) = 0 := by
        obtain ⟨Bh, _, hBh⟩ := hHj_grad_le j
        have hFj_loc : ContDiffOn ℝ 2 (Fj j) (ball z₀ r \ {0}) :=
          ((hFj_smooth j).mono (t := ball z₀ r \ {0}) fun w hw ↦
            ⟨hcb_sub (ball_subset_closedBall (hcb_z₀ (closedBall_subset_closedBall hr.2.le (ball_subset_closedBall hw.1)))), hw.2⟩).of_le (by simp)
        have h := integral_grad_inner_eq_neg_integral_mul_laplacian_of_punctured
          (u := Hj j) (v := fun ζ ↦ Fj j ζ - Hj j ζ) hr.1 h0r
          (hHj_grad_int j)
          (integrableOn_zero.congr_fun (fun w hw ↦ by
            simp [(hHj_harm j w hw).2.self_of_nhds]) measurableSet_ball)
          ⟨r / 2, ⟨half_pos hr.1, half_lt_self hr.1⟩, Bh, fun s hs θ ↦ by
            have hmem : circleMap z₀ s θ ∈ ball z₀ r := by
              rw [mem_ball_iff_norm, show circleMap z₀ s θ - z₀ = circleMap 0 s θ by simp [circleMap],
                norm_circleMap_zero, abs_of_pos ((half_pos hr.1).trans hs.1)]
              exact hs.2
            calc |fderiv ℝ (Hj j) (circleMap z₀ s θ) (Complex.exp (θ * I))|
                ≤ ‖fderiv ℝ (Hj j) (circleMap z₀ s θ)‖ * ‖Complex.exp (θ * I)‖ := (fderiv ℝ (Hj j) _).le_opNorm _
              _ ≤ Bh * 1 := by simp [hBh _ hmem]
              _ = Bh := mul_one _⟩
          (((hFj_cont j).mono (closedBall_subset_closedBall hr.2.le |>.trans (hcb_z₀.trans (ball_subset_closedBall.trans hcb_sub)))).sub (hHj_cont j))
          (fun w hw ↦ by simp [hHj_sph j hw])
          ((hFj_loc.sub (((hHj_harm j).contDiffOn.of_le (by simp)).mono sdiff_subset)).of_le (by simp))
          (hsub_grad_int j)
          (((hHj_harm j).contDiffOn.of_le (by simp)).mono sdiff_subset)
        simpa [show ∫ w in ball z₀ r, (Fj j w - Hj j w) * Δ (Hj j) w = 0 from
          setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ by simp [(hHj_harm j w hw).2.self_of_nhds]] using h
      have hgreenF_j (j : Fin d) :
          ∫ w in ball z₀ r,
            (fderiv ℝ (Fj j) w 1 * fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w 1 +
              fderiv ℝ (Fj j) w I * fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w I) =
          -∫ w in ball z₀ r, (Fj j w - Hj j w) * Δ (Fj j) w := by
        have hFj_loc : ContDiffOn ℝ 2 (Fj j) (ball z₀ r \ {0}) :=
          ((hFj_smooth j).mono (t := ball z₀ r \ {0}) fun w hw ↦
            ⟨hcb_sub (ball_subset_closedBall (hcb_z₀ (closedBall_subset_closedBall hr.2.le (ball_subset_closedBall hw.1)))), hw.2⟩).of_le (by simp)
        exact integral_grad_inner_eq_neg_integral_mul_laplacian_of_punctured
          (u := Fj j) (v := fun ζ ↦ Fj j ζ - Hj j ζ) hr.1 h0r
          (hFj_grad_int j) (hFj_lap_int j) (hFj_bd_ann j)
          (((hFj_cont j).mono (closedBall_subset_closedBall hr.2.le |>.trans (hcb_z₀.trans (ball_subset_closedBall.trans hcb_sub)))).sub (hHj_cont j))
          (fun w hw ↦ by simp [hHj_sph j hw])
          ((hFj_loc.sub (((hHj_harm j).contDiffOn.of_le (by simp)).mono sdiff_subset)).of_le (by simp))
          (hsub_grad_int j)
          hFj_loc
      have hint_pair {f g : ℂ → ℝ}
          (hf : IntegrableOn (fun w ↦ ‖fderiv ℝ f w‖ ^ 2) (ball z₀ r))
          (hg : IntegrableOn (fun w ↦ ‖fderiv ℝ g w‖ ^ 2) (ball z₀ r)) :
          IntegrableOn (fun w ↦ fderiv ℝ f w 1 * fderiv ℝ g w 1 + fderiv ℝ f w I * fderiv ℝ g w I) (ball z₀ r) := by
        refine (hf.add hg).mono' ?_ (ae_of_all _ fun w ↦ ?_)
        · exact (((ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp_aestronglyMeasurable
            (measurable_fderiv ℝ f).aestronglyMeasurable).mul
            ((ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp_aestronglyMeasurable
            (measurable_fderiv ℝ g).aestronglyMeasurable)).add
            (((ContinuousLinearMap.apply ℝ ℝ I).continuous.comp_aestronglyMeasurable
            (measurable_fderiv ℝ f).aestronglyMeasurable).mul
            ((ContinuousLinearMap.apply ℝ ℝ I).continuous.comp_aestronglyMeasurable
            (measurable_fderiv ℝ g).aestronglyMeasurable))
        · have h1 : |fderiv ℝ f w 1| ≤ ‖fderiv ℝ f w‖ := by simpa using (fderiv ℝ f w).le_opNorm 1
          have h2 : |fderiv ℝ g w 1| ≤ ‖fderiv ℝ g w‖ := by simpa using (fderiv ℝ g w).le_opNorm 1
          have h3 : |fderiv ℝ f w I| ≤ ‖fderiv ℝ f w‖ := by simpa using (fderiv ℝ f w).le_opNorm I
          have h4 : |fderiv ℝ g w I| ≤ ‖fderiv ℝ g w‖ := by simpa using (fderiv ℝ g w).le_opNorm I
          rw [Real.norm_eq_abs]
          calc |fderiv ℝ f w 1 * fderiv ℝ g w 1 + fderiv ℝ f w I * fderiv ℝ g w I|
              ≤ ‖fderiv ℝ f w‖ * ‖fderiv ℝ g w‖ + ‖fderiv ℝ f w‖ * ‖fderiv ℝ g w‖ :=
                (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; gcongr)
            _ ≤ ‖fderiv ℝ f w‖ ^ 2 + ‖fderiv ℝ g w‖ ^ 2 := by
                nlinarith [sq_nonneg (‖fderiv ℝ f w‖ - ‖fderiv ℝ g w‖)]
      -- Energy decomposition `E(H) = D - E(F - H)`.
      have hdecomp : D r = (∑ j : Fin d, ∫ w in ball z₀ r, (fderiv ℝ (Hj j) w 1 ^ 2 + fderiv ℝ (Hj j) w I ^ 2)) +
          (∑ j : Fin d, ∫ w in ball z₀ r,
            (fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w 1 ^ 2 + fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w I ^ 2)) := by
        have hsum_D : D r = ∑ j : Fin d, ∫ w in ball z₀ r, (fderiv ℝ (Fj j) w 1 ^ 2 + fderiv ℝ (Fj j) w I ^ 2) := by
          dsimp only [D]
          rw [← integral_finsetSum Finset.univ (f := fun j w ↦ fderiv ℝ (Fj j) w 1 ^ 2 + fderiv ℝ (Fj j) w I ^ 2) fun j _ ↦
            (hint_pair (hFj_grad_int j) (hFj_grad_int j)).congr (ae_of_all _ fun w ↦ by ring)]
          refine setIntegral_congr_ae measurableSet_ball ?_
          filter_upwards [show ∀ᵐ w : ℂ, w ≠ 0 by rw [ae_iff]; simp] with w hw0 hw
          have hFd : DifferentiableAt ℝ F w :=
            (hsmooth.contDiffAt (((isOpen_ball.inter isClosed_singleton.isOpen_compl)).mem_nhds
              ⟨hcb_sub (ball_subset_closedBall (hcb_z₀ (closedBall_subset_closedBall hr.2.le (ball_subset_closedBall hw)))), hw0⟩)).differentiableAt (by simp)
          have hfd (j : Fin d) (v : ℂ) : fderiv ℝ (Fj j) w v = ⟪b j, fderiv ℝ F w v⟫_ℝ := by
            have h1 := ((innerSL ℝ (b j)).hasFDerivAt.comp w hFd.hasFDerivAt).fderiv
            change fderiv ℝ (innerSL ℝ (b j) ∘ F) w v = _
            rw [h1]; rfl
          simp_rw [hfd, Finset.sum_add_distrib]
          unfold conformalEnergyDensity
          congr 1
          · simpa [Real.norm_eq_abs, sq_abs] using (b.sum_sq_inner_right (fderiv ℝ F w 1)).symm
          · simpa [Real.norm_eq_abs, sq_abs] using (b.sum_sq_inner_right (fderiv ℝ F w I)).symm
        rw [hsum_D, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : ∫ w in ball z₀ r, (fderiv ℝ (Fj j) w 1 ^ 2 + fderiv ℝ (Fj j) w I ^ 2) =
            (∫ w in ball z₀ r, (fderiv ℝ (Hj j) w 1 ^ 2 + fderiv ℝ (Hj j) w I ^ 2)) +
            (∫ w in ball z₀ r, (fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w 1 ^ 2 + fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w I ^ 2)) +
            2 * ∫ w in ball z₀ r, (fderiv ℝ (Hj j) w 1 * fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w 1 +
              fderiv ℝ (Hj j) w I * fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w I) := by
          have hi1 : Integrable (fun w ↦ fderiv ℝ (Hj j) w 1 ^ 2 + fderiv ℝ (Hj j) w I ^ 2)
              (volume.restrict (ball z₀ r)) :=
            (hint_pair (hHj_grad_int j) (hHj_grad_int j)).congr (ae_of_all _ fun w ↦ by ring)
          have hi2 : Integrable (fun w ↦ fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w 1 ^ 2 +
              fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w I ^ 2) (volume.restrict (ball z₀ r)) :=
            (hint_pair (hsub_grad_int j) (hsub_grad_int j)).congr (ae_of_all _ fun w ↦ by ring)
          have hi3 : Integrable (fun w ↦ fderiv ℝ (Hj j) w 1 * fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w 1 +
              fderiv ℝ (Hj j) w I * fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w I) (volume.restrict (ball z₀ r)) :=
            hint_pair (hHj_grad_int j) (hsub_grad_int j)
          rw [← integral_const_mul, ← integral_add hi1 hi2,
            ← integral_add (f := fun w ↦ (fderiv ℝ (Hj j) w 1 ^ 2 + fderiv ℝ (Hj j) w I ^ 2) +
              (fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w 1 ^ 2 + fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w I ^ 2))
              (hi1.add hi2) (hi3.const_mul 2)]
          refine setIntegral_congr_ae measurableSet_ball ?_
          filter_upwards [show ∀ᵐ w : ℂ, w ≠ 0 by rw [ae_iff]; simp] with w hw0 hw
          have hFd : DifferentiableAt ℝ (Fj j) w :=
            ((hFj_smooth j).contDiffAt (((isOpen_ball.inter isClosed_singleton.isOpen_compl)).mem_nhds
              ⟨hcb_sub (ball_subset_closedBall (hcb_z₀ (closedBall_subset_closedBall hr.2.le (ball_subset_closedBall hw)))), hw0⟩)).differentiableAt (by simp)
          have hHd : DifferentiableAt ℝ (Hj j) w :=
            ((hHj_harm j).contDiffOn.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
          have hsub_fd (v : ℂ) : fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w v = fderiv ℝ (Fj j) w v - fderiv ℝ (Hj j) w v := by
            have h1 := (hFd.hasFDerivAt.sub hHd.hasFDerivAt).fderiv
            change fderiv ℝ (Fj j - Hj j) w v = _
            rw [h1]; rfl
          rw [hsub_fd 1, hsub_fd I]; ring
        rw [h1, horth_j j, mul_zero, add_zero]
      -- Bound `E(F - H) = - ∫ ⟪F - H, Δ F⟫ ≤ (1 / 8) * D r`.
      have hEFH_le : (∑ j : Fin d, ∫ w in ball z₀ r,
          (fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w 1 ^ 2 + fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w I ^ 2)) ≤
          (1 / 8 : ℝ) * D r := by
        have heq_sub (j : Fin d) :
            ∫ w in ball z₀ r, (fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w 1 ^ 2 + fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w I ^ 2) =
            -∫ w in ball z₀ r, (Fj j w - Hj j w) * Δ (Fj j) w := by
          have h1 : ∫ w in ball z₀ r, (fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w 1 ^ 2 + fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w I ^ 2) =
              (∫ w in ball z₀ r, (fderiv ℝ (Fj j) w 1 * fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w 1 +
                fderiv ℝ (Fj j) w I * fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w I)) -
              (∫ w in ball z₀ r, (fderiv ℝ (Hj j) w 1 * fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w 1 +
                fderiv ℝ (Hj j) w I * fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w I)) := by
            rw [← integral_sub (hint_pair (hFj_grad_int j) (hsub_grad_int j))
              (hint_pair (hHj_grad_int j) (hsub_grad_int j))]
            refine setIntegral_congr_ae measurableSet_ball ?_
            filter_upwards [show ∀ᵐ w : ℂ, w ≠ 0 by rw [ae_iff]; simp] with w hw0 hw
            have hFd : DifferentiableAt ℝ (Fj j) w :=
              ((hFj_smooth j).contDiffAt (((isOpen_ball.inter isClosed_singleton.isOpen_compl)).mem_nhds
                ⟨hcb_sub (ball_subset_closedBall (hcb_z₀ (closedBall_subset_closedBall hr.2.le (ball_subset_closedBall hw)))), hw0⟩)).differentiableAt (by simp)
            have hHd : DifferentiableAt ℝ (Hj j) w :=
              ((hHj_harm j).contDiffOn.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
            have hsub_fd (v : ℂ) : fderiv ℝ (fun ζ ↦ Fj j ζ - Hj j ζ) w v = fderiv ℝ (Fj j) w v - fderiv ℝ (Hj j) w v := by
              rw [fderiv_fun_sub hFd hHd]; rfl
            rw [hsub_fd 1, hsub_fd I]; ring
          rw [h1, hgreenF_j j, horth_j j, sub_zero]
        simp_rw [heq_sub, Finset.sum_neg_distrib]
        have hint_vj (j : Fin d) : IntegrableOn (fun w ↦ (Fj j w - Hj j w) * Δ (Fj j) w) (ball z₀ r) := by
          refine ((hFj_lap_int j).const_mul (2 * ε_uc)).mono' ?_ ?_
          · have hcont_v : ContinuousOn (fun w ↦ Fj j w - Hj j w) (ball z₀ r) :=
              (((hFj_cont j).mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hr.2.le |>.trans
                (hcb_z₀.trans (ball_subset_closedBall.trans hcb_sub))))).sub
                ((hHj_cont j).mono ball_subset_closedBall))
            have hsm : ContDiffOn ℝ 2 (Fj j) (ball z₀ r \ {0}) :=
              ((hFj_smooth j).mono (t := ball z₀ r \ {0}) fun w hw ↦
                ⟨hcb_sub (ball_subset_closedBall (hcb_z₀ (closedBall_subset_closedBall hr.2.le (ball_subset_closedBall hw.1)))), hw.2⟩).of_le (by simp)
            have hc := hsm.continuousOn_laplacian (isOpen_ball.inter isClosed_singleton.isOpen_compl)
            have hae := hc.aestronglyMeasurable (μ := volume) (measurableSet_ball.diff (measurableSet_singleton 0))
            rw [Measure.restrict_congr_set (show (ball z₀ r \ {0} : Set ℂ) =ᵐ[volume] ball z₀ r by
              rw [Filter.eventuallyEqSet_iff]; filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with w hw
              simp [by simpa using hw])] at hae
            exact (hcont_v.aestronglyMeasurable measurableSet_ball).mul hae
          · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
            rw [norm_mul, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have h1 : |Fj j w - Hj j w| = |⟪b j, F w - H w⟫_ℝ| := by
              congr 1; simp only [Fj, H, inner_sub_right, inner_sum, real_inner_smul_right,
                orthonormal_iff_ite.mp b.orthonormal]; simp [Hj]
            rw [h1]
            calc |⟪b j, F w - H w⟫_ℝ| ≤ ‖b j‖ * ‖F w - H w‖ := abs_real_inner_le_norm _ _
              _ = ‖F w - H w‖ := by rw [b.orthonormal.1 j, one_mul]
              _ ≤ ‖F w - F z₀‖ + ‖H w - F z₀‖ := by
                  simpa [sub_sub_sub_cancel_right] using norm_sub_le (F w - F z₀) (H w - F z₀)
              _ ≤ ε_uc + ε_uc := add_le_add
                  (hosc w (closedBall_subset_closedBall hr.2.le (ball_subset_closedBall hw))) (hH_osc w hw)
              _ = 2 * ε_uc := by ring
        rw [← integral_finsetSum _ fun j _ ↦ hint_vj j]
        calc -(∫ w in ball z₀ r, ∑ j : Fin d, (Fj j w - Hj j w) * Δ (Fj j) w)
            ≤ ‖∫ w in ball z₀ r, ∑ j : Fin d, (Fj j w - Hj j w) * Δ (Fj j) w‖ := neg_le_abs _
          _ ≤ ∫ w in ball z₀ r, ‖∑ j : Fin d, (Fj j w - Hj j w) * Δ (Fj j) w‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ w in ball z₀ r, (1 / 8 : ℝ) * conformalEnergyDensity F w := by
              refine setIntegral_mono_ae_restrict (integrable_finsetSum _ fun j _ ↦ hint_vj j).norm
                ((hD_int.mono_set (ball_subset_ball hr.2.le)).const_mul (1 / 8 : ℝ)) ?_
              filter_upwards [ae_restrict_mem measurableSet_ball,
                ae_restrict_of_ae (show ∀ᵐ w : ℂ, w ≠ 0 by rw [ae_iff]; simp)] with w hw hw0
              have hw34 : w ∈ ball (0 : ℂ) (3 / 4) \ {0} :=
                ⟨hcb_z₀ (closedBall_subset_closedBall hr.2.le (ball_subset_closedBall hw)), hw0⟩
              have hw1 : w ∈ ball (0 : ℂ) 1 \ {0} := ⟨hcb_sub (ball_subset_closedBall hw34.1), hw0⟩
              have hsum_eq : ∑ j : Fin d, (Fj j w - Hj j w) * Δ (Fj j) w = ⟪F w - H w, Δ F w⟫_ℝ := by
                have hlap (j : Fin d) : Δ (Fj j) w = ⟪b j, Δ F w⟫_ℝ :=
                  laplacian_innerSL_comp (b j) (hsmooth.contDiffAt (((isOpen_ball.inter isClosed_singleton.isOpen_compl)).mem_nhds hw1) |>.of_le (by simp))
                have hsub (j : Fin d) : Fj j w - Hj j w = ⟪F w - H w, b j⟫_ℝ := by
                  rw [real_inner_comm]
                  simp only [Fj, H, inner_sub_right, inner_sum, real_inner_smul_right,
                    orthonormal_iff_ite.mp b.orthonormal]; simp [Hj]
                simp_rw [hsub, hlap]
                exact b.sum_inner_mul_inner (F w - H w) (Δ F w)
              rw [Real.norm_eq_abs, hsum_eq]
              have hFH_le : ‖F w - H w‖ ≤ 2 * ε_uc := by
                have := norm_sub_le (F w - F z₀) (H w - F z₀)
                rw [sub_sub_sub_cancel_right] at this
                linarith [hosc w (closedBall_subset_closedBall hr.2.le (ball_subset_closedBall hw)), hH_osc w hw]
              have hΔ_le : ‖Δ F w‖ ≤ (M / 4) * conformalEnergyDensity F w := by
                rw [conformalEnergyDensity_eq_two_mul_norm_sq (hnorm w hw1) (horth w hw1)]
                linarith [hΔ_bound w hw34]
              have hεM : (2 * ε_uc) * (M / 4) ≤ 1 / 8 := by
                dsimp only [ε_uc]
                rw [show 2 * (1 / (4 * (M + 1))) * (M / 4) = M / (8 * (M + 1)) by field_simp; ring]
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                linarith
              calc |⟪F w - H w, Δ F w⟫_ℝ|
                  ≤ ‖F w - H w‖ * ‖Δ F w‖ := abs_real_inner_le_norm _ _
                _ ≤ (2 * ε_uc) * ((M / 4) * conformalEnergyDensity F w) :=
                    mul_le_mul hFH_le hΔ_le (norm_nonneg _) (by positivity)
                _ = ((2 * ε_uc) * (M / 4)) * conformalEnergyDensity F w := by ring
                _ ≤ (1 / 8 : ℝ) * conformalEnergyDensity F w := by
                    gcongr; unfold conformalEnergyDensity; positivity
          _ = (1 / 8 : ℝ) * D r := integral_const_mul _ _
      linarith [hH_en]
    -- Integrate `(7 / 4) * D(r) ≤ r * s(r)` via `integral_ball_eq_radial_and_integrableOn` and `morrey_decay_of_radial_ineq`.
    obtain ⟨hs_int, hD_eq⟩ := integral_ball_eq_radial_and_integrableOn hρ₀
      (fun z ↦ by unfold conformalEnergyDensity; positivity) hD_int
    let s : ℝ → ℝ := fun r ↦ r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      conformalEnergyDensity F (circleMap z₀ r θ)
    have hnn_s : ∀ r ∈ Ioc 0 ρ₀, 0 ≤ s r := fun r hr ↦
      mul_nonneg hr.1.le (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦ by
        unfold conformalEnergyDensity; positivity)
    have hineq_ae : ∀ᵐ r ∂volume.restrict (Ioo 0 ρ₀),
        (7 / 4 : ℝ) * (∫ t in Ioc 0 r, s t) ≤ r * s r := by
      have hne : ∀ᵐ r ∂volume.restrict (Ioo 0 ρ₀), r ≠ ‖z₀‖ :=
        ae_restrict_of_ae (by rw [ae_iff]; simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with r hr hrne
      have h0r : (0 : ℂ) ∉ sphere z₀ r := by
        simp [hrne.symm]
      rw [← hD_eq r (Ioo_subset_Ioc_self hr)]
      linarith [hdiff_ineq r hr h0r]
    rw [hD_eq ρ hρ]
    calc ∫ t in Ioc 0 ρ, s t
        ≤ ((∫ t in Ioc 0 ρ₀, s t) / ρ₀ ^ (7 / 4 : ℝ)) * ρ ^ (7 / 4 : ℝ) :=
          morrey_decay_of_radial_ineq hρ₀ hnn_s hs_int hineq_ae hρ
      _ = (D ρ₀ / ρ₀ ^ (7 / 4 : ℝ)) * ρ ^ (7 / 4 : ℝ) := by rw [← hD_eq ρ₀ ⟨hρ₀, le_rfl⟩]
      _ ≤ (D_max / ρ₀ ^ (7 / 4 : ℝ)) * ρ ^ (7 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hD_le_max (Real.rpow_nonneg hρ₀.le _))
            (Real.rpow_nonneg hρ.1.le _)
  -- Step 5: Two-step Heinz point-picking ⇒ `‖DF(z)‖ ≤ C₂ ‖z‖ ^ (-1 / 8)`.
  obtain ⟨ρ₀, hρ₀, hρ₀_le, C₁, hC₁, hdec⟩ := hdecay
  obtain ⟨ρ₁, hρ₁, hρ₁_le, C₂, hC₂, hheinz⟩ := heinz_gradient_bound
    (K := M / 2) hρ₀ hρ₀_le hC₁ (by positivity) (hsmooth.of_le (by simp)) hΔ_bound hdec
  have hDF_L8 : IntegrableOn (fun z ↦ ‖fderiv ℝ F z‖ ^ 8) (ball (0 : ℂ) ρ₁) := by
    refine ((integrableOn_inv_norm_ball hρ₁).const_mul (C₂ ^ 8)).mono'
      ((measurable_fderiv ℝ F).aestronglyMeasurable.norm.pow 8) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (show ∀ᵐ z : ℂ, z ≠ 0 by rw [ae_iff]; simp)] with z hz hz0
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hheinz z ⟨hz, hz0⟩) 8
    rw [mul_pow, ← Real.rpow_natCast (‖z‖ ^ _), ← Real.rpow_mul (norm_nonneg z)] at h1
    simpa [Real.rpow_neg_one] using h1
  have hΔF_L4 : IntegrableOn (fun z ↦ ‖Δ F z‖ ^ 4) (ball (0 : ℂ) ρ₁) := by
    refine (hDF_L8.const_mul ((M / 2) ^ 4)).mono' ?_ ?_
    · have hΔm : AEStronglyMeasurable (Δ F) (volume.restrict (ball (0 : ℂ) ρ₁)) := by
        have hc : ContinuousOn (Δ F) (ball (0 : ℂ) ρ₁ \ {0}) := by
          have hs : ContDiffOn ℝ 2 F (ball (0 : ℂ) ρ₁ \ {0}) :=
            (hsmooth.mono (t := ball (0 : ℂ) ρ₁ \ {0}) fun z hz ↦
              ⟨hcb_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hz.1)), hz.2⟩).of_le (by simp)
          exact hs.continuousOn_laplacian (isOpen_ball.inter isClosed_singleton.isOpen_compl)
        have hae : AEStronglyMeasurable (Δ F) (volume.restrict (ball (0 : ℂ) ρ₁ \ {0})) :=
          hc.aestronglyMeasurable (measurableSet_ball.diff (measurableSet_singleton 0))
        rwa [Measure.restrict_congr_set (show (ball (0 : ℂ) ρ₁ \ {0} : Set ℂ) =ᵐ[volume] ball (0 : ℂ) ρ₁ by
          rw [Filter.eventuallyEqSet_iff]; filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with z hz
          simp [by simpa using hz])] at hae
      exact hΔm.norm.pow 4
    · filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (show ∀ᵐ z : ℂ, z ≠ 0 by rw [ae_iff]; simp)] with z hz hz0
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (hΔ_bound z ⟨ball_subset_ball (by linarith) hz, hz0⟩) 4
      rw [mul_pow, ← pow_mul] at h1
      simpa using h1
  -- Step 6: `u_j = complexGrad (Fj j) ∈ W^{1, 4}_loc(ball 0 ρ₁)` ⇒ `F ∈ C^{1, 1/2}` near `0`.
  have hC1_half : ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ 1 F (ball (0 : ℂ) r) ∧
      ∃ H : ℝ≥0, HolderOnWith H (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ 1 F) (closedBall (0 : ℂ) (r / 2)) := by
    let Ω₁ : Opens ℂ := ⟨ball (0 : ℂ) ρ₁, isOpen_ball⟩
    have hFj_grad_sq (j : Fin d) : IntegrableOn (fun z ↦ ‖fderiv ℝ (Fj j) z‖ ^ 2) Ω₁ := by
      refine (henergy.mono_set (ball_subset_ball (by linarith))).mono'
        ((measurable_fderiv ℝ (Fj j)).aestronglyMeasurable.norm.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (show ∀ᵐ z : ℂ, z ≠ 0 by rw [ae_iff]; simp)] with z hz hz0
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hFd : DifferentiableAt ℝ F z :=
        (hsmooth.contDiffAt (((isOpen_ball.inter isClosed_singleton.isOpen_compl)).mem_nhds
          ⟨hcb_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hz)), hz0⟩)).differentiableAt (by simp)
      have hfd := ((innerSL ℝ (b j)).hasFDerivAt.comp z hFd.hasFDerivAt).fderiv
      change ‖fderiv ℝ (innerSL ℝ (b j) ∘ F) z‖ ^ 2 ≤ _
      rw [hfd]
      have hle : ‖(innerSL ℝ (b j)).comp (fderiv ℝ F z)‖ ≤ ‖fderiv ℝ F z‖ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc ‖innerSL ℝ (b j)‖ * ‖fderiv ℝ F z‖ ≤ 1 * ‖fderiv ℝ F z‖ := by
              gcongr; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
              simpa [innerSL_apply_apply, b.orthonormal.1 j] using abs_real_inner_le_norm (b j) v
          _ = ‖fderiv ℝ F z‖ := one_mul _
      nlinarith [norm_nonneg ((innerSL ℝ (b j)).comp (fderiv ℝ F z)), norm_nonneg (fderiv ℝ F z)]
    have hFj_lap_L4 (j : Fin d) : IntegrableOn (fun z ↦ ‖Δ (Fj j) z‖ ^ 4) Ω₁ := by
      refine hΔF_L4.mono' ?_ ?_
      · have hsm : ContDiffOn ℝ 2 (Fj j) (ball (0 : ℂ) ρ₁ \ {0}) :=
          ((hFj_smooth j).mono (t := ball (0 : ℂ) ρ₁ \ {0}) fun z hz ↦
            ⟨hcb_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hz.1)), hz.2⟩).of_le (by simp)
        have hc := hsm.continuousOn_laplacian (isOpen_ball.inter isClosed_singleton.isOpen_compl)
        have hae := hc.aestronglyMeasurable (μ := volume) (measurableSet_ball.diff (measurableSet_singleton 0))
        rw [Measure.restrict_congr_set (show (ball (0 : ℂ) ρ₁ \ {0} : Set ℂ) =ᵐ[volume] ball (0 : ℂ) ρ₁ by
          rw [Filter.eventuallyEqSet_iff]; filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with z hz
          simp [by simpa using hz])] at hae
        exact hae.norm.pow 4
      · filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (show ∀ᵐ z : ℂ, z ≠ 0 by rw [ae_iff]; simp)] with z hz hz0
        rw [Real.norm_of_nonneg (by positivity)]
        have hlap : Δ (Fj j) z = ⟪b j, Δ F z⟫_ℝ :=
          laplacian_innerSL_comp (b j) (hsmooth.contDiffAt (((isOpen_ball.inter isClosed_singleton.isOpen_compl)).mem_nhds
            ⟨hcb_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hz)), hz0⟩) |>.of_le (by simp))
        have hle : |Δ (Fj j) z| ≤ ‖Δ F z‖ := by
          rw [hlap]
          calc |⟪b j, Δ F z⟫_ℝ| ≤ ‖b j‖ * ‖Δ F z‖ := abs_real_inner_le_norm _ _
            _ = ‖Δ F z‖ := by rw [b.orthonormal.1 j, one_mul]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 4
    have hFj_lap_L1 (j : Fin d) : IntegrableOn (Δ (Fj j)) Ω₁ := by
      refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).add (hFj_lap_L4 j)).mono' ?_
        (ae_of_all _ fun z ↦ by
          change ‖Δ (Fj j) z‖ ≤ 1 + ‖Δ (Fj j) z‖ ^ 4
          by_cases hle : ‖Δ (Fj j) z‖ ≤ 1
          · linarith [pow_nonneg (norm_nonneg (Δ (Fj j) z)) 4]
          · have hge : 1 ≤ ‖Δ (Fj j) z‖ := le_of_not_ge hle
            have : ‖Δ (Fj j) z‖ ≤ ‖Δ (Fj j) z‖ ^ 4 := by
              calc ‖Δ (Fj j) z‖ = ‖Δ (Fj j) z‖ * 1 := (mul_one _).symm
                _ ≤ ‖Δ (Fj j) z‖ * ‖Δ (Fj j) z‖ ^ 3 := by gcongr; exact one_le_pow₀ hge
                _ = ‖Δ (Fj j) z‖ ^ 4 := by ring
            linarith)
      have hsm : ContDiffOn ℝ 2 (Fj j) (ball (0 : ℂ) ρ₁ \ {0}) :=
        ((hFj_smooth j).mono (t := ball (0 : ℂ) ρ₁ \ {0}) fun z hz ↦
          ⟨hcb_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hz.1)), hz.2⟩).of_le (by simp)
      have hc := hsm.continuousOn_laplacian (isOpen_ball.inter isClosed_singleton.isOpen_compl)
      have hae := hc.aestronglyMeasurable (μ := volume) (measurableSet_ball.diff (measurableSet_singleton 0))
      rwa [Measure.restrict_congr_set (show (ball (0 : ℂ) ρ₁ \ {0} : Set ℂ) =ᵐ[volume] ball (0 : ℂ) ρ₁ by
        rw [Filter.eventuallyEqSet_iff]; filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with z hz
        simp [by simpa using hz])] at hae
    have huj_hol (j : Fin d) : ∃ u_rep : ℂ → ℂ, ∃ H : ℝ≥0,
        HolderOnWith H (1 / 2 : ℝ≥0) u_rep (closedBall (0 : ℂ) (ρ₁ / 16)) ∧
        u_rep =ᵐ[volume.restrict (ball (0 : ℂ) (ρ₁ / 16))] complexGrad (Fj j) := by
      have hFj_sm2 : ContDiffOn ℝ 2 (Fj j) (ball (0 : ℂ) ρ₁ \ {0}) :=
        ((hFj_smooth j).mono (t := ball (0 : ℂ) ρ₁ \ {0}) fun z hz ↦
          ⟨hcb_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hz.1)), hz.2⟩).of_le (by simp)
      have hw := hasWeakConjWirtingerDerivOn_complexGrad_of_punctured hρ₁ hFj_sm2
        (hFj_grad_sq j) (hFj_lap_L1 j)
      have hu_meas : AEStronglyMeasurable (complexGrad (Fj j)) (volume.restrict Ω₁) :=
        ((Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_aestronglyMeasurable
            (measurable_fderiv ℝ (Fj j)).aestronglyMeasurable)).sub
          (aestronglyMeasurable_const.mul (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
            ((ContinuousLinearMap.apply ℝ ℝ I).continuous.comp_aestronglyMeasurable
              (measurable_fderiv ℝ (Fj j)).aestronglyMeasurable)))).restrict
      have hu_L4 : MemLp (complexGrad (Fj j)) 4 (volume.restrict Ω₁) := by
        have hsq8 : IntegrableOn (fun z ↦ ‖complexGrad (Fj j) z‖ ^ 8) Ω₁ := by
          refine (hDF_L8.const_mul (Real.sqrt 2 ^ 8)).mono' (hu_meas.norm.pow 8) ?_
          filter_upwards [ae_restrict_mem measurableSet_ball,
            ae_restrict_of_ae (show ∀ᵐ z : ℂ, z ≠ 0 by rw [ae_iff]; simp)] with z hz hz0
          rw [Real.norm_of_nonneg (by positivity)]
          have hFd : DifferentiableAt ℝ F z :=
            (hsmooth.contDiffAt (((isOpen_ball.inter isClosed_singleton.isOpen_compl)).mem_nhds
              ⟨hcb_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hz)), hz0⟩)).differentiableAt (by simp)
          have hle : ‖complexGrad (Fj j) z‖ ≤ Real.sqrt 2 * ‖fderiv ℝ F z‖ :=
            (norm_complexGrad_le_norm_fderiv _ _).trans (by
              gcongr
              have hfd := ((innerSL ℝ (b j)).hasFDerivAt.comp z hFd.hasFDerivAt).fderiv
              change ‖fderiv ℝ (innerSL ℝ (b j) ∘ F) z‖ ≤ ‖fderiv ℝ F z‖
              rw [hfd]
              refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
              calc ‖innerSL ℝ (b j)‖ * ‖fderiv ℝ F z‖ ≤ 1 * ‖fderiv ℝ F z‖ := by
                    gcongr; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
                    simpa [innerSL_apply_apply, b.orthonormal.1 j] using abs_real_inner_le_norm (b j) v
                _ = ‖fderiv ℝ F z‖ := one_mul _)
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 8
        have h4 : IntegrableOn (fun z ↦ ‖complexGrad (Fj j) z‖ ^ 4) Ω₁ :=
          ((integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).add hsq8).mono'
            (hu_meas.norm.pow 4)
            (ae_of_all _ fun z ↦ by
              rw [Real.norm_of_nonneg (by positivity)]
              change ‖complexGrad (Fj j) z‖ ^ 4 ≤ 1 + ‖complexGrad (Fj j) z‖ ^ 8
              nlinarith [sq_nonneg (‖complexGrad (Fj j) z‖ ^ 4 - 1)])
        change eLpNorm (complexGrad (Fj j)) 4 (volume.restrict Ω₁) < (∞ : ℝ≥0∞)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hu_meas]
        have hfin : ∫⁻ z in Ω₁, ‖complexGrad (Fj j) z‖ₑ ^ (4 : ℝ) < (∞ : ℝ≥0∞) := by
          have heq : (∫⁻ z in Ω₁, ‖complexGrad (Fj j) z‖ₑ ^ (4 : ℝ)) =
              ∫⁻ z in Ω₁, ‖‖complexGrad (Fj j) z‖ ^ 4‖ₑ := by
            refine lintegral_congr fun z ↦ ?_
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
              Real.eNorm_eq_ofReal (by positivity), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          rw [heq]; exact h4.2
        exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne
      have hf_meas : AEStronglyMeasurable (fun z ↦ (2 : ℂ)⁻¹ * (Δ (Fj j) z : ℂ)) (volume.restrict Ω₁) :=
        aestronglyMeasurable_const.mul (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
          (hFj_lap_L1 j).aestronglyMeasurable)
      have hf_L4 : MemLp (fun z ↦ (2 : ℂ)⁻¹ * (Δ (Fj j) z : ℂ)) 4 (volume.restrict Ω₁) := by
        change eLpNorm (fun z ↦ (2 : ℂ)⁻¹ * (Δ (Fj j) z : ℂ)) 4 (volume.restrict Ω₁) < (∞ : ℝ≥0∞)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf_meas]
        have hfin : ∫⁻ z in Ω₁, ‖(2 : ℂ)⁻¹ * (Δ (Fj j) z : ℂ)‖ₑ ^ (4 : ℝ) < (∞ : ℝ≥0∞) := by
          have := ((hFj_lap_L4 j).const_mul ((1 / 2 : ℝ) ^ 4)).2
          refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_) this
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
            ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
            Real.eNorm_eq_ofReal (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_real, mul_pow]
          norm_num
        exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne
      obtain ⟨V, hV_sub, -, hV_Ω₁, _, hC⟩ :=
        TauCeti.exists_hasWeakFDerivOn_eLpNorm_le_of_hasWeakConjWirtingerDerivOn_of_le
          (F := ℂ) (p := 4) (r := 4) (U := Ω₁) (by norm_num) (by norm_num) le_rfl
          (isCompact_closedBall (0 : ℂ) (3 * ρ₁ / 4)) (closedBall_subset_ball (by linarith))
      obtain ⟨Dj, hDj, hDj_n⟩ := hC (complexGrad (Fj j)) (fun z ↦ (2 : ℂ)⁻¹ * (Δ (Fj j) z : ℂ)) hu_L4 hf_L4 hw
      have hu_V : MemLp (complexGrad (Fj j)) 4 (volume.restrict V) :=
        hu_L4.mono_measure (Measure.restrict_mono (subset_closure.trans hV_Ω₁) le_rfl)
      have hDj_V : MemLp Dj 4 (volume.restrict V) :=
        hDj_n.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
          (ENNReal.add_lt_top.2 ⟨hf_L4.eLpNorm_lt_top, hu_L4.eLpNorm_lt_top⟩))
      have hre_norm : ‖Complex.reCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        fun z ↦ by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z
      have him_norm : ‖Complex.imCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        fun z ↦ by simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z
      have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
      obtain ⟨wj_re, hre_val, -⟩ := exists_w1pOfComplexCLM Complex.reCLM hre_norm hu_V hDj_V hDj
      obtain ⟨wj_im, him_val, -⟩ := exists_w1pOfComplexCLM Complex.imCLM him_norm hu_V hDj_V hDj
      obtain ⟨CM, -, hCM⟩ := TauCeti.W1p.exists_holderOnWith_preciseRepresentative
        (E := ℂ) (mu := volume) (p := 4) (by simp only [Complex.finrank_real_complex]; norm_num)
      have hdiam : ∀ x ∈ closedBall (0 : ℂ) (ρ₁ / 16), ∀ y ∈ closedBall (0 : ℂ) (ρ₁ / 16),
          dist x y ≤ ρ₁ / 8 := fun x hx y hy ↦ by
        linarith [dist_triangle x 0 y, mem_closedBall.mp hx, (by simpa [dist_comm] using mem_closedBall.mp hy : dist 0 y ≤ ρ₁ / 16)]
      have hthick : cthickening (2 * (ρ₁ / 8)) (closedBall (0 : ℂ) (ρ₁ / 16)) ⊆ (V : Set ℂ) := by
        rw [cthickening_closedBall (by linarith) (by linarith)]
        exact (closedBall_subset_closedBall (by linarith)).trans hV_sub
      let u_re := TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value wj_re)
      let u_im := TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value wj_im)
      have hH_re := hCM wj_re (K := closedBall (0 : ℂ) (ρ₁ / 16)) (R := ρ₁ / 8) hdiam hthick
      have hH_im := hCM wj_im (K := closedBall (0 : ℂ) (ρ₁ / 16)) (R := ρ₁ / 8) hdiam hthick
      have hsub_16 : ball (0 : ℂ) (ρ₁ / 16) ⊆ (V : Set ℂ) :=
        ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hV_sub)
      let u_rep : ℂ → ℂ := fun z ↦ ⟨u_re z, u_im z⟩
      have hre_ae : u_re =ᵐ[volume.restrict (ball (0 : ℂ) (ρ₁ / 16))] fun z ↦ (complexGrad (Fj j) z).re :=
        ae_restrict_of_ae_restrict_of_subset hsub_16
          ((TauCeti.W1p.ae_eq_preciseRepresentative wj_re).symm.trans hre_val)
      have him_ae : u_im =ᵐ[volume.restrict (ball (0 : ℂ) (ρ₁ / 16))] fun z ↦ (complexGrad (Fj j) z).im :=
        ae_restrict_of_ae_restrict_of_subset hsub_16
          ((TauCeti.W1p.ae_eq_preciseRepresentative wj_im).symm.trans him_val)
      let C_re : ℝ≥0 := (CM * ‖TauCeti.W1p.gradient wj_re‖).toNNReal
      let C_im : ℝ≥0 := (CM * ‖TauCeti.W1p.gradient wj_im‖).toNNReal
      refine ⟨u_rep, C_re + C_im, ?_, ?_⟩
      · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
        have hexp : (((1 : ℝ≥0∞) - ↑(Module.finrank ℝ ℂ) / 4).toNNReal : ℝ) = 1 / 2 := by
          rw [Complex.finrank_real_complex]
          have h1 : (1 : ℝ≥0∞) - (2 : ℕ) / 4 = ENNReal.ofReal (1 / 2) := by
            rw [show ((2 : ℕ) : ℝ≥0∞) / 4 = ENNReal.ofReal (1 / 2) by
              rw [show (1 / 2 : ℝ) = 2 / 4 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
              simp,
              show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
              ← ENNReal.ofReal_sub 1 (by norm_num)]
            norm_num
          rw [h1, show ENNReal.ofReal (1 / 2) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by
            rw [← ENNReal.ofReal_coe_nnreal]; norm_num,
            ENNReal.toNNReal_coe]
          norm_num
        have h1 : |u_re x - u_re y| ≤ (C_re : ℝ) * dist x y ^ (1 / 2 : ℝ) := by
          have hd := hH_re.dist_le hx hy
          rw [Real.dist_eq, hexp] at hd
          exact hd
        have h2 : |u_im x - u_im y| ≤ (C_im : ℝ) * dist x y ^ (1 / 2 : ℝ) := by
          have hd := hH_im.dist_le hx hy
          rw [Real.dist_eq, hexp] at hd
          exact hd
        rw [dist_eq_norm]
        calc ‖u_rep x - u_rep y‖
            ≤ |(u_rep x - u_rep y).re| + |(u_rep x - u_rep y).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = |u_re x - u_re y| + |u_im x - u_im y| := rfl
          _ ≤ (C_re : ℝ) * dist x y ^ (1 / 2 : ℝ) + (C_im : ℝ) * dist x y ^ (1 / 2 : ℝ) := add_le_add h1 h2
          _ = ((C_re + C_im : ℝ≥0) : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
              push_cast; ring
      · filter_upwards [hre_ae, him_ae] with z hzr hzi
        exact Complex.ext hzr hzi
    choose u_rep Hu hHu_hol hHu_ae using huj_hol
    let D : ℂ → ℂ →L[ℝ] E := fun z ↦
      ∑ j : Fin d, (Complex.reCLM.comp (ContinuousLinearMap.mulLeftRight ℝ ℂ (u_rep j z) 1)).smulRight (b j)
    have hD_cont : ContinuousOn D (ball (0 : ℂ) (ρ₁ / 16)) := by
      refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
      have huc : ContinuousOn (u_rep j) (closedBall (0 : ℂ) (ρ₁ / 16)) := (hHu_hol j).continuousOn (by norm_num)
      let L_emb : ℂ →L[ℝ] ℂ →L[ℝ] E :=
        ((ContinuousLinearMap.smulRightL ℝ ℂ E).flip (b j)).comp
          (((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ) Complex.reCLM).comp
            ((ContinuousLinearMap.mulLeftRight ℝ ℂ).flip 1))
      exact L_emb.continuous.comp_continuousOn (huc.mono ball_subset_closedBall)
    have hD_ae : D =ᵐ[volume.restrict (ball (0 : ℂ) (ρ₁ / 16))] fderiv ℝ F := by
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (show ∀ᵐ z : ℂ, z ≠ 0 by rw [ae_iff]; simp),
        Filter.eventually_all.mpr hHu_ae] with z hz hz0 hzu
      have hFd : DifferentiableAt ℝ F z :=
        (hsmooth.contDiffAt (((isOpen_ball.inter isClosed_singleton.isOpen_compl)).mem_nhds
          ⟨hcb_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hz)), hz0⟩)).differentiableAt (by simp)
      ext v
      have hFz : fderiv ℝ F z v = ∑ j : Fin d, ⟪b j, fderiv ℝ F z v⟫_ℝ • b j := (b.sum_repr' _).symm
      rw [hFz]
      simp only [D, sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
        ContinuousLinearMap.mulLeftRight_apply, mul_one]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [hzu j]
      have hfd (w : ℂ) : fderiv ℝ (Fj j) z w = ⟪b j, fderiv ℝ F z w⟫_ℝ := by
        have h1 := ((innerSL ℝ (b j)).hasFDerivAt.comp z hFd.hasFDerivAt).fderiv
        change fderiv ℝ (innerSL ℝ (b j) ∘ F) z w = _
        rw [h1]; rfl
      have hv : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
      conv_rhs => rw [hv, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rw [← hfd 1, ← hfd I, complexGrad]
      simp [Complex.mul_re, Complex.mul_im]; ring
    have hFw_sub : TauCeti.HasWeakFDerivOn volume ⟨ball (0 : ℂ) (ρ₁ / 16), isOpen_ball⟩ F D :=
      (hF_weak.mono (ball_subset_ball (by linarith))).congr_ae_deriv hD_ae.symm
    have hF_c1 : ContDiffOn ℝ 1 F (ball (0 : ℂ) (ρ₁ / 16)) :=
      hFw_sub.contDiffOn_succ (hcont.mono (ball_subset_ball (by linarith)))
        (contDiffOn_zero.mpr hD_cont)
    refine ⟨ρ₁ / 16, by positivity, hF_c1, ∑ j : Fin d, Hu j, ?_⟩
    have hfeq : ∀ z ∈ ball (0 : ℂ) (ρ₁ / 16), fderiv ℝ F z = D z := fun z hz ↦
      hFw_sub.fderiv_eq_of_continuousOn (hcont.mono (ball_subset_ball (by linarith))) hD_cont hz
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have he : iteratedFDeriv ℝ 1 F = (continuousMultilinearCurryFin1 ℝ ℂ E).symm ∘ fderiv ℝ F :=
      funext fun z ↦ by ext m; simp [iteratedFDeriv_one_apply]
    rw [he, Function.comp_apply, Function.comp_apply, (continuousMultilinearCurryFin1 ℝ ℂ E).symm.dist_map,
      hfeq x (closedBall_subset_ball (by linarith) hx), hfeq y (closedBall_subset_ball (by linarith) hy)]
    rw [dist_eq_norm]
    have hD_norm : ‖D x - D y‖ ≤ ∑ j : Fin d, ‖u_rep j x - u_rep j y‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
      simp only [D, sub_apply, sum_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        Complex.reCLM_apply, ContinuousLinearMap.mulLeftRight_apply, mul_one,
        ← Finset.sum_sub_distrib, ← sub_smul, ← Complex.sub_re, ← sub_mul]
      calc ‖∑ j : Fin d, ((u_rep j x - u_rep j y) * v).re • b j‖
          ≤ ∑ j : Fin d, ‖((u_rep j x - u_rep j y) * v).re • b j‖ := norm_sum_le _ _
        _ = ∑ j : Fin d, |((u_rep j x - u_rep j y) * v).re| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 j, mul_one]
        _ ≤ ∑ j : Fin d, ‖u_rep j x - u_rep j y‖ * ‖v‖ := by
            refine Finset.sum_le_sum fun j _ ↦ (Complex.abs_re_le_norm _).trans_eq (norm_mul _ _)
        _ = (∑ j : Fin d, ‖u_rep j x - u_rep j y‖) * ‖v‖ := by rw [← Finset.sum_mul]
    calc ‖D x - D y‖ ≤ ∑ j : Fin d, ‖u_rep j x - u_rep j y‖ := hD_norm
      _ ≤ ∑ j : Fin d, (Hu j : ℝ) * dist x y ^ (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simpa [dist_eq_norm] using (hHu_hol j).dist_le
            (closedBall_subset_closedBall (by linarith) hx)
            (closedBall_subset_closedBall (by linarith) hy)
      _ = ((∑ j : Fin d, Hu j : ℝ≥0) : ℝ) * dist x y ^ (1 / 2 : ℝ) := by push_cast; rw [← Finset.sum_mul]
  -- Step 7: Induction on `k : ℕ` via `Pompeiu/Weak` + `Pompeiu/Holder/Higher` ⇒ `C^{k+1, 1/2}` near `0`.
  have hboot : ∀ k : ℕ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
      ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) F (ball (0 : ℂ) r) ∧
      ∃ H : ℝ≥0, HolderOnWith H (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ (k + 1) F) (closedBall (0 : ℂ) (r / 2)) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨r, hr, hcd, H, hH⟩ := hC1_half
      refine ⟨min r (1 / 2), lt_min hr (by norm_num), min_le_right _ _,
        hcd.mono (ball_subset_ball (min_le_left _ _)), H,
        hH.mono (closedBall_subset_closedBall (by linarith [min_le_left r (1 / 2)]))⟩
    | succ k ih =>
      obtain ⟨r, hr, hr_le, hF_cd, HF, hHF⟩ := ih
      let r1 : ℝ := r / 4
      let r2 : ℝ := 3 * r / 8
      let r3 : ℝ := r / 2
      have hr1 : 0 < r1 := by dsimp only [r1]; linarith
      have hr12 : r1 < r2 := by dsimp only [r1, r2]; linarith
      have hr23 : r2 < r3 := by dsimp only [r2, r3]; linarith
      have hr3r : r3 < r := by dsimp only [r3]; linarith
      let χ : ContDiffBump (0 : ℂ) := ⟨r1, r2, hr1, hr12⟩
      have hF_k : ContDiffOn ℝ (k : ℕ∞ω) F (ball (0 : ℂ) r) := hF_cd.of_le (by norm_cast; omega)
      have hDF_k : ContDiffOn ℝ (k : ℕ∞ω) (fderiv ℝ F) (ball (0 : ℂ) r) :=
        hF_cd.fderiv_of_isOpen isOpen_ball (by norm_cast)
      have hDF_H : ∃ H, HolderOnWith H (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ k (fderiv ℝ F)) (closedBall (0 : ℂ) r3) :=
        ⟨HF, by
          have he : iteratedFDeriv ℝ k (fderiv ℝ F) =
              (continuousMultilinearCurryRightEquiv' ℝ k ℂ E) ∘ iteratedFDeriv ℝ (k + 1) F :=
            funext fun x ↦ by simp [iteratedFDeriv_succ_eq_comp_right]
          rw [he]
          exact (LinearIsometryEquiv.isometry _).comp_holderOnWith hHF⟩
      have hF_H : ∃ H, HolderOnWith H (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ k F) (closedBall (0 : ℂ) r3) :=
        holderOnWith_half_of_contDiffOn_one (by linarith) hr3r
          (contDiffOn_iteratedFDeriv_of_isOpen isOpen_ball k hF_cd)
      have hd1_cd : ContDiffOn ℝ (k : ℕ∞ω) (fun z ↦ fderiv ℝ F z 1) (ball (0 : ℂ) r) :=
        (ContinuousLinearMap.apply ℝ E (1 : ℂ)).contDiff.comp_contDiffOn hDF_k
      have hdI_cd : ContDiffOn ℝ (k : ℕ∞ω) (fun z ↦ fderiv ℝ F z I) (ball (0 : ℂ) r) :=
        (ContinuousLinearMap.apply ℝ E I).contDiff.comp_contDiffOn hDF_k
      have hd1_H : ∃ H, HolderOnWith H (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ k (fun z ↦ fderiv ℝ F z 1)) (closedBall (0 : ℂ) r3) := by
        obtain ⟨H, hH⟩ := hDF_H
        refine ⟨‖ContinuousLinearMap.apply ℝ E (1 : ℂ)‖₊ * H, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
        rw [dist_eq_norm, show (fun z ↦ fderiv ℝ F z 1) = (ContinuousLinearMap.apply ℝ E (1 : ℂ)) ∘ fderiv ℝ F from rfl,
          (ContinuousLinearMap.apply ℝ E (1 : ℂ)).iteratedFDeriv_comp_left
            (hDF_k.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr3r hx))) le_rfl,
          (ContinuousLinearMap.apply ℝ E (1 : ℂ)).iteratedFDeriv_comp_left
            (hDF_k.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr3r hy))) le_rfl]
        have hsub_cm : (ContinuousLinearMap.apply ℝ E (1 : ℂ)).compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ F) x) -
            (ContinuousLinearMap.apply ℝ E (1 : ℂ)).compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ F) y) =
            (ContinuousLinearMap.apply ℝ E (1 : ℂ)).compContinuousMultilinearMap
              (iteratedFDeriv ℝ k (fderiv ℝ F) x - iteratedFDeriv ℝ k (fderiv ℝ F) y) := by
          ext m; simp
        rw [hsub_cm]
        exact ((ContinuousLinearMap.apply ℝ E (1 : ℂ)).norm_compContinuousMultilinearMap_le _).trans (by
          have hd := hH.dist_le hx hy
          rw [dist_eq_norm] at hd
          have h1 := mul_le_mul_of_nonneg_left hd (norm_nonneg (ContinuousLinearMap.apply ℝ E (1 : ℂ)))
          simpa only [← mul_assoc, coe_nnNorm, NNReal.coe_mul] using h1)
      have hdI_H : ∃ H, HolderOnWith H (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ k (fun z ↦ fderiv ℝ F z I)) (closedBall (0 : ℂ) r3) := by
        obtain ⟨H, hH⟩ := hDF_H
        refine ⟨‖ContinuousLinearMap.apply ℝ E I‖₊ * H, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
        rw [dist_eq_norm, show (fun z ↦ fderiv ℝ F z I) = (ContinuousLinearMap.apply ℝ E I) ∘ fderiv ℝ F from rfl,
          (ContinuousLinearMap.apply ℝ E I).iteratedFDeriv_comp_left
            (hDF_k.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr3r hx))) le_rfl,
          (ContinuousLinearMap.apply ℝ E I).iteratedFDeriv_comp_left
            (hDF_k.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr3r hy))) le_rfl]
        have hsub_cm : (ContinuousLinearMap.apply ℝ E I).compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ F) x) -
            (ContinuousLinearMap.apply ℝ E I).compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ F) y) =
            (ContinuousLinearMap.apply ℝ E I).compContinuousMultilinearMap
              (iteratedFDeriv ℝ k (fderiv ℝ F) x - iteratedFDeriv ℝ k (fderiv ℝ F) y) := by
          ext m; simp
        rw [hsub_cm]
        exact ((ContinuousLinearMap.apply ℝ E I).norm_compContinuousMultilinearMap_le _).trans (by
          have hd := hH.dist_le hx hy
          rw [dist_eq_norm] at hd
          have h1 := mul_le_mul_of_nonneg_left hd (norm_nonneg (ContinuousLinearMap.apply ℝ E I))
          simpa only [← mul_assoc, coe_nnNorm, NNReal.coe_mul] using h1)
      -- Show `shrinkerRHS F` is `C^{k, 1/2}` on `closedBall 0 r3` using the bilinear lemma.
      let B_in : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
      let B_sm : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
      have hterm1 := contDiffOn_and_holderOnWith_iteratedFDeriv_bilinear B_sm k (by linarith) hr3r
        (contDiffOn_and_holderOnWith_iteratedFDeriv_bilinear B_in k (by linarith) hr3r hd1_cd hd1_cd hd1_H hd1_H).1
        hF_k
        (contDiffOn_and_holderOnWith_iteratedFDeriv_bilinear B_in k (by linarith) hr3r hd1_cd hd1_cd hd1_H hd1_H).2
        hF_H
      have hterm2 := contDiffOn_and_holderOnWith_iteratedFDeriv_bilinear B_sm k (by linarith) hr3r
        (contDiffOn_and_holderOnWith_iteratedFDeriv_bilinear B_in k (by linarith) hr3r hF_k hd1_cd hF_H hd1_H).1
        hd1_cd
        (contDiffOn_and_holderOnWith_iteratedFDeriv_bilinear B_in k (by linarith) hr3r hF_k hd1_cd hF_H hd1_H).2
        hd1_H
      have hterm3 := contDiffOn_and_holderOnWith_iteratedFDeriv_bilinear B_sm k (by linarith) hr3r
        (contDiffOn_and_holderOnWith_iteratedFDeriv_bilinear B_in k (by linarith) hr3r hF_k hdI_cd hF_H hdI_H).1
        hdI_cd
        (contDiffOn_and_holderOnWith_iteratedFDeriv_bilinear B_in k (by linarith) hr3r hF_k hdI_cd hF_H hdI_H).2
        hdI_H
      have hrhs_eq : ∀ z, shrinkerRHS F z =
          -(1 / 2 : ℝ) • (B_sm (B_in (fderiv ℝ F z 1) (fderiv ℝ F z 1)) (F z) -
            B_sm (B_in (F z) (fderiv ℝ F z 1)) (fderiv ℝ F z 1) -
            B_sm (B_in (F z) (fderiv ℝ F z I)) (fderiv ℝ F z I)) := by
        intro z
        have hin (u v : E) : B_in u v = ⟪u, v⟫_ℝ := rfl
        have hsm (c : ℝ) (v : E) : B_sm c v = c • v := rfl
        rw [shrinkerRHS, hin, hin, hin, hsm, hsm, hsm, real_inner_self_eq_norm_sq]
      have hstep_j (j : Fin d) :
          ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) (complexGrad (Fj j)) (ball (0 : ℂ) r1) ∧
          ∃ H, HolderOnWith H (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j))) (closedBall (0 : ℂ) (r1 / 2)) := by
        let gj : ℂ → ℂ := fun z ↦ χ z • ((2 : ℂ)⁻¹ * (⟪b j, shrinkerRHS F z⟫_ℝ : ℂ))
        have hgj_supp : Function.support gj ⊆ closedBall (0 : ℂ) r2 := by
          intro z hz
          have hχz : z ∈ Function.support (χ : ℂ → ℝ) := fun h0 ↦ hz (by simp [gj, h0])
          have hsub := χ.support_eq ▸ hχz
          exact ball_subset_closedBall (by simpa [χ] using hsub)
        have hχ_H : ∃ H, HolderOnWith H (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ k (χ : ℂ → ℝ)) (closedBall (0 : ℂ) r3) :=
          holderOnWith_half_of_contDiffOn_one (by linarith) hr3r
            (contDiffOn_iteratedFDeriv_of_isOpen isOpen_ball k
              ((χ.contDiff (n := ((k + 1 : ℕ) : ℕ∞))).contDiffOn))
        have hfj_cd_H :
            ContDiffOn ℝ (k : ℕ∞ω) (fun z ↦ (2 : ℂ)⁻¹ * (⟪b j, shrinkerRHS F z⟫_ℝ : ℂ)) (ball (0 : ℂ) r) ∧
            ∃ H, HolderOnWith H (1 / 2 : ℝ≥0)
              (iteratedFDeriv ℝ k (fun z ↦ (2 : ℂ)⁻¹ * (⟪b j, shrinkerRHS F z⟫_ℝ : ℂ))) (closedBall (0 : ℂ) r3) := by
          let L : E →L[ℝ] ℂ := (ContinuousLinearMap.mulLeftRight ℝ ℂ (2 : ℂ)⁻¹ 1).comp
            (Complex.ofRealCLM.comp (innerSL ℝ (b j)))
          have hL_eq : (fun z ↦ (2 : ℂ)⁻¹ * (⟪b j, shrinkerRHS F z⟫_ℝ : ℂ)) = fun z ↦ L (shrinkerRHS F z) := by
            ext z; simp [L]
          rw [hL_eq]
          have hr_cd : ContDiffOn ℝ (k : ℕ∞ω) (shrinkerRHS F) (ball (0 : ℂ) r) := by
            rw [show shrinkerRHS F = _ from funext hrhs_eq]
            exact ((hterm1.1.sub hterm2.1).sub hterm3.1).const_smul _
          refine ⟨L.contDiff.comp_contDiffOn hr_cd, ?_⟩
          obtain ⟨H1, hH1⟩ := hterm1.2
          obtain ⟨H2, hH2⟩ := hterm2.2
          obtain ⟨H3, hH3⟩ := hterm3.2
          refine ⟨‖L‖₊ * ((1 / 2 : ℝ≥0) * (H1 + H2 + H3)), HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
          rw [dist_eq_norm, show (fun z ↦ L (shrinkerRHS F z)) = L ∘ shrinkerRHS F from rfl,
            L.iteratedFDeriv_comp_left
              (hr_cd.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr3r hx))) le_rfl,
            L.iteratedFDeriv_comp_left
              (hr_cd.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr3r hy))) le_rfl]
          have hsub_le : ‖iteratedFDeriv ℝ k (shrinkerRHS F) x - iteratedFDeriv ℝ k (shrinkerRHS F) y‖ ≤
              ((1 / 2 : ℝ≥0) * (H1 + H2 + H3) : ℝ≥0) * dist x y ^ (1 / 2 : ℝ) := by
            let t1 : ℂ → E := fun z ↦ B_sm (B_in (fderiv ℝ F z 1) (fderiv ℝ F z 1)) (F z)
            let t2 : ℂ → E := fun z ↦ B_sm (B_in (F z) (fderiv ℝ F z 1)) (fderiv ℝ F z 1)
            let t3 : ℂ → E := fun z ↦ B_sm (B_in (F z) (fderiv ℝ F z Complex.I)) (fderiv ℝ F z Complex.I)
            have hsc (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r3) :
                iteratedFDeriv ℝ k (shrinkerRHS F) z =
                  -(1 / 2 : ℝ) • ((iteratedFDeriv ℝ k t1 z - iteratedFDeriv ℝ k t2 z) - iteratedFDeriv ℝ k t3 z) := by
              rw [show shrinkerRHS F = (-(1 / 2 : ℝ)) • fun w ↦ (t1 w - t2 w) - t3 w from funext hrhs_eq]
              have h1a : ContDiffAt ℝ (k : ℕ∞ω) t1 z :=
                hterm1.1.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr3r hz))
              have h2a : ContDiffAt ℝ (k : ℕ∞ω) t2 z :=
                hterm2.1.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr3r hz))
              have h3a : ContDiffAt ℝ (k : ℕ∞ω) t3 z :=
                hterm3.1.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr3r hz))
              rw [iteratedFDeriv_const_smul_apply ((h1a.sub h2a).sub h3a)]
              congr 1
              exact (iteratedFDeriv_sub_apply (f := t1 - t2) (g := t3) (h1a.sub h2a) h3a).trans
                (by rw [iteratedFDeriv_sub_apply h1a h2a])
            rw [hsc x hx, hsc y hy, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            have ht1 : ‖iteratedFDeriv ℝ k t1 x - iteratedFDeriv ℝ k t1 y‖ ≤ (H1 : ℝ) * dist x y ^ (1 / 2 : ℝ) := by
              simpa [dist_eq_norm] using hH1.dist_le hx hy
            have ht2 : ‖iteratedFDeriv ℝ k t2 x - iteratedFDeriv ℝ k t2 y‖ ≤ (H2 : ℝ) * dist x y ^ (1 / 2 : ℝ) := by
              simpa [dist_eq_norm] using hH2.dist_le hx hy
            have ht3 : ‖iteratedFDeriv ℝ k t3 x - iteratedFDeriv ℝ k t3 y‖ ≤ (H3 : ℝ) * dist x y ^ (1 / 2 : ℝ) := by
              simpa [dist_eq_norm] using hH3.dist_le hx hy
            have htri : ‖((iteratedFDeriv ℝ k t1 x - iteratedFDeriv ℝ k t2 x) - iteratedFDeriv ℝ k t3 x) -
                  ((iteratedFDeriv ℝ k t1 y - iteratedFDeriv ℝ k t2 y) - iteratedFDeriv ℝ k t3 y)‖ ≤
                ((H1 : ℝ) + H2 + H3) * dist x y ^ (1 / 2 : ℝ) := by
              have hre : ((iteratedFDeriv ℝ k t1 x - iteratedFDeriv ℝ k t2 x) - iteratedFDeriv ℝ k t3 x) -
                    ((iteratedFDeriv ℝ k t1 y - iteratedFDeriv ℝ k t2 y) - iteratedFDeriv ℝ k t3 y) =
                  (iteratedFDeriv ℝ k t1 x - iteratedFDeriv ℝ k t1 y) -
                  (iteratedFDeriv ℝ k t2 x - iteratedFDeriv ℝ k t2 y) -
                  (iteratedFDeriv ℝ k t3 x - iteratedFDeriv ℝ k t3 y) := by abel
              rw [hre]
              calc ‖(iteratedFDeriv ℝ k t1 x - iteratedFDeriv ℝ k t1 y) -
                      (iteratedFDeriv ℝ k t2 x - iteratedFDeriv ℝ k t2 y) -
                      (iteratedFDeriv ℝ k t3 x - iteratedFDeriv ℝ k t3 y)‖
                  ≤ ‖(iteratedFDeriv ℝ k t1 x - iteratedFDeriv ℝ k t1 y) -
                      (iteratedFDeriv ℝ k t2 x - iteratedFDeriv ℝ k t2 y)‖ +
                    ‖iteratedFDeriv ℝ k t3 x - iteratedFDeriv ℝ k t3 y‖ := norm_sub_le _ _
                _ ≤ (‖iteratedFDeriv ℝ k t1 x - iteratedFDeriv ℝ k t1 y‖ +
                      ‖iteratedFDeriv ℝ k t2 x - iteratedFDeriv ℝ k t2 y‖) +
                    ‖iteratedFDeriv ℝ k t3 x - iteratedFDeriv ℝ k t3 y‖ := add_le_add_left (norm_sub_le _ _) _
                _ ≤ ((H1 : ℝ) * dist x y ^ (1 / 2 : ℝ) + (H2 : ℝ) * dist x y ^ (1 / 2 : ℝ)) +
                    (H3 : ℝ) * dist x y ^ (1 / 2 : ℝ) := add_le_add (add_le_add ht1 ht2) ht3
                _ = ((H1 : ℝ) + H2 + H3) * dist x y ^ (1 / 2 : ℝ) := by ring
            calc (1 / 2 : ℝ) * ‖((iteratedFDeriv ℝ k t1 x - iteratedFDeriv ℝ k t2 x) - iteratedFDeriv ℝ k t3 x) -
                    ((iteratedFDeriv ℝ k t1 y - iteratedFDeriv ℝ k t2 y) - iteratedFDeriv ℝ k t3 y)‖
                ≤ (1 / 2 : ℝ) * (((H1 : ℝ) + H2 + H3) * dist x y ^ (1 / 2 : ℝ)) := by gcongr
              _ = _ := by push_cast; ring
          have hsub_cm : L.compContinuousMultilinearMap (iteratedFDeriv ℝ k (shrinkerRHS F) x) -
              L.compContinuousMultilinearMap (iteratedFDeriv ℝ k (shrinkerRHS F) y) =
              L.compContinuousMultilinearMap
                (iteratedFDeriv ℝ k (shrinkerRHS F) x - iteratedFDeriv ℝ k (shrinkerRHS F) y) := by
            ext m; simp
          rw [hsub_cm]
          exact (L.norm_compContinuousMultilinearMap_le _).trans (by
            have h1 := mul_le_mul_of_nonneg_left hsub_le (norm_nonneg L)
            simpa only [← mul_assoc, coe_nnNorm, NNReal.coe_mul,
              show ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) by norm_num] using h1)
        have hgj_cd_H := contDiffOn_and_holderOnWith_iteratedFDeriv_bilinear
          (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ) k (by linarith) hr3r
          ((χ.contDiff (n := (k : ℕ∞))).contDiffOn) hfj_cd_H.1 hχ_H hfj_cd_H.2
        have hgj_glob_cd : ContDiff ℝ (k : ℕ∞ω) gj := by
          rw [contDiff_iff_contDiffAt]; intro x
          by_cases hx : x ∈ ball (0 : ℂ) r
          · exact hgj_cd_H.1.contDiffAt (isOpen_ball.mem_nhds hx)
          · have hnot : x ∉ closedBall (0 : ℂ) r2 := fun h ↦ hx (closedBall_subset_ball (by linarith) h)
            have hev : gj =ᶠ[𝓝 x] 0 := by
              filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
              exact by_contra fun hne ↦ hw (hgj_supp hne)
            exact contDiffAt_const.congr_of_eventuallyEq hev
        have hgj_supp_k : Function.support (iteratedFDeriv ℝ k gj) ⊆ closedBall (0 : ℂ) r2 := by
          intro x hx
          by_contra hnot
          have hev : gj =ᶠ[𝓝 x] 0 := by
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
            exact by_contra fun hne ↦ hw (hgj_supp hne)
          exact hx (by
            rw [(hev.iteratedFDeriv ℝ k).self_of_nhds]
            change iteratedFDeriv ℝ k (fun _ : ℂ ↦ (0 : ℂ)) x = 0
            cases k with
            | zero => ext m; simp
            | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)])
        obtain ⟨Hg_glob, hHg_glob⟩ := holderWith_of_holderOnWith_of_support_subset
          (by norm_num) (by linarith) hr23 hgj_supp_k hgj_cd_H.2.choose_spec
        have hM_ex : ∃ Mg : ℝ≥0, ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i gj x‖ ≤ Mg := by
          have hb (i : ℕ) (hi : i ≤ k) : ∃ Mi : ℝ, ∀ x, ‖iteratedFDeriv ℝ i gj x‖ ≤ Mi := by
            have hhc : HasCompactSupport gj :=
              HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r2) hgj_supp
            exact ((hgj_glob_cd.continuous_iteratedFDeriv (by exact_mod_cast hi)).norm.bddAbove_range_of_hasCompactSupport
              (hhc.iteratedFDeriv i).norm).imp fun _ h x ↦ h ⟨x, rfl⟩
          choose Mi hMi using hb
          refine ⟨∑ i ∈ Finset.range (k + 1), (if h : i ≤ k then Mi i h else 0).toNNReal, fun i hi x ↦ ?_⟩
          calc ‖iteratedFDeriv ℝ i gj x‖
              ≤ ((if h : i ≤ k then Mi i h else 0).toNNReal : ℝ) := by
                simp only [hi, ↓reduceDIte]; exact (hMi i hi x).trans (Real.le_coe_toNNReal _)
            _ ≤ _ := by
                exact_mod_cast Finset.single_le_sum (f := fun i ↦ (if h : i ≤ k then Mi i h else 0).toNNReal)
                  (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
        obtain ⟨Mg, hMg⟩ := hM_ex
        obtain ⟨Cg, hCg⟩ := TauCeti.exists_contDiffOn_holderOnWith_iteratedFDeriv_cauchyTransform
          (F := ℂ) k (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num) (0 : ℂ) (r := r2) (R := r1 / 2)
          (by linarith) (by linarith)
        obtain ⟨hCT_cd, hCT_H, _⟩ := hCg hgj_glob_cd hgj_supp hHg_glob hMg
        have hgj_int : Integrable gj :=
          hgj_glob_cd.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r2) hgj_supp)
        have hFj_grad2 : IntegrableOn (fun z ↦ ‖fderiv ℝ (Fj j) z‖ ^ 2) (ball (0 : ℂ) r1) := by
          have hcb1 : closedBall (0 : ℂ) r1 ⊆ ball (0 : ℂ) r := closedBall_subset_ball (by linarith)
          exact (((hF_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_cast; omega)).mono hcb1).norm.pow 2
            |>.integrableOn_compact (isCompact_closedBall 0 r1)).mono_set ball_subset_closedBall |>.mono'
            ((measurable_fderiv ℝ (Fj j)).aestronglyMeasurable.norm.pow 2)
            (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              have hFd : DifferentiableAt ℝ F z :=
                (hF_cd.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))).differentiableAt (by norm_cast)
              change ‖fderiv ℝ (innerSL ℝ (b j) ∘ F) z‖ ^ 2 ≤ ‖fderiv ℝ F z‖ ^ 2
              rw [((innerSL ℝ (b j)).hasFDerivAt.comp z hFd.hasFDerivAt).fderiv]
              have hle : ‖(innerSL ℝ (b j)).comp (fderiv ℝ F z)‖ ≤ ‖fderiv ℝ F z‖ := by
                refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
                calc ‖innerSL ℝ (b j)‖ * ‖fderiv ℝ F z‖ ≤ 1 * ‖fderiv ℝ F z‖ := by
                      gcongr; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
                      simpa [innerSL_apply_apply, b.orthonormal.1 j] using abs_real_inner_le_norm (b j) v
                  _ = ‖fderiv ℝ F z‖ := one_mul _
              nlinarith [norm_nonneg ((innerSL ℝ (b j)).comp (fderiv ℝ F z)), norm_nonneg (fderiv ℝ F z)])
        have hFj_lap_eq : ∀ z ∈ ball (0 : ℂ) r1 \ {0},
            (2 : ℂ)⁻¹ * (Δ (Fj j) z : ℂ) = gj z := by
          intro z hz
          have hχ1 : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz.1)
          have hz1 : z ∈ ball (0 : ℂ) 1 \ {0} :=
            ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
          have hlap : Δ (Fj j) z = ⟪b j, Δ F z⟫_ℝ :=
            laplacian_innerSL_comp (b j) (hsmooth.contDiffAt (((isOpen_ball.inter isClosed_singleton.isOpen_compl)).mem_nhds hz1) |>.of_le (by simp))
          simp [gj, hχ1, hlap, hpde_eq z hz1]
        have hFj_lap_int : IntegrableOn (Δ (Fj j)) (ball (0 : ℂ) r1) := by
          refine ((hgj_int.integrableOn (s := ball (0 : ℂ) r1)).norm.const_mul 2).mono' ?_ ?_
          · have hsm : ContDiffOn ℝ 2 (Fj j) (ball (0 : ℂ) r1 \ {0}) :=
              ((hFj_smooth j).mono (t := ball (0 : ℂ) r1 \ {0}) fun z hz ↦
                ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩).of_le (by simp)
            have hc := hsm.continuousOn_laplacian (isOpen_ball.inter isClosed_singleton.isOpen_compl)
            have hae := hc.aestronglyMeasurable (μ := volume) (measurableSet_ball.diff (measurableSet_singleton 0))
            rwa [Measure.restrict_congr_set (show (ball (0 : ℂ) r1 \ {0} : Set ℂ) =ᵐ[volume] ball (0 : ℂ) r1 by
              rw [Filter.eventuallyEqSet_iff]; filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with z hz
              simp [by simpa using hz])] at hae
          · filter_upwards [ae_restrict_mem measurableSet_ball,
              ae_restrict_of_ae (show ∀ᵐ z : ℂ, z ≠ 0 by rw [ae_iff]; simp)] with z hz hz0
            have h := congrArg norm (hFj_lap_eq z ⟨hz, hz0⟩)
            rw [norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_real] at h
            linarith
        have hwk : TauCeti.HasWeakConjWirtingerDerivOn volume ⟨ball (0 : ℂ) r1, isOpen_ball⟩
            (complexGrad (Fj j)) gj := by
          refine (hasWeakConjWirtingerDerivOn_complexGrad_of_punctured hr1
            (((hFj_smooth j).mono (t := ball (0 : ℂ) r1 \ {0}) fun z hz ↦
              ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩).of_le (by simp))
            hFj_grad2 hFj_lap_int).congr_ae_deriv ?_
          filter_upwards [ae_restrict_mem measurableSet_ball,
            ae_restrict_of_ae (show ∀ᵐ z : ℂ, z ≠ 0 by rw [ae_iff]; simp)] with z hz hz0
          exact hFj_lap_eq z ⟨hz, hz0⟩
        obtain ⟨vj, hvj_hol, hvj_ae⟩ := hwk.exists_differentiableOn_ae_eq_cauchyTransform_add hgj_int
        have hvj_cd : ContDiffOn ℝ ∞ vj (ball (0 : ℂ) r1) :=
          (hvj_hol.contDiffOn (n := ∞) isOpen_ball).restrict_scalars ℝ
        have hcg_eq : EqOn (complexGrad (Fj j)) (TauCeti.cauchyTransform gj + vj) (ball (0 : ℂ) r1) :=
          Measure.eqOn_open_of_ae_eq hvj_ae isOpen_ball
            (contDiffOn_complexGrad (n := 0) isOpen_ball (by
              have h1 : ContDiffOn ℝ ((0 + 1 : ℕ) : ℕ∞ω) (Fj j) (ball (0 : ℂ) r1) :=
                (innerSL ℝ (b j)).contDiff.comp_contDiffOn
                  ((hF_cd.mono (ball_subset_ball (by linarith))).of_le (by norm_cast; omega))
              simpa using h1)).continuousOn
            ((hCT_cd.mono (ball_subset_ball (by linarith))).continuousOn.add hvj_hol.continuousOn)
        refine ⟨((hCT_cd.mono (ball_subset_ball (by linarith))).add (hvj_cd.of_le (by simp))).congr hcg_eq, ?_⟩
        obtain ⟨Hv, hHv⟩ := holderOnWith_half_of_contDiffOn_one (by linarith) (half_lt_self hr1)
          (contDiffOn_iteratedFDeriv_of_isOpen isOpen_ball (k + 1) (hvj_cd.of_le (by simp)))
        refine ⟨Cg * (Hg_glob + Mg) + Hv, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
        have hpt (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (r1 / 2)) :
            iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j)) z =
              iteratedFDeriv ℝ (k + 1) (TauCeti.cauchyTransform gj) z +
              iteratedFDeriv ℝ (k + 1) vj z := by
          have hev : complexGrad (Fj j) =ᶠ[𝓝 z] TauCeti.cauchyTransform gj + vj := by
            filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hr1) hz)] with w hw
            exact hcg_eq hw
          rw [(hev.iteratedFDeriv ℝ (k + 1)).self_of_nhds]
          exact iteratedFDeriv_add_apply
            (hCT_cd.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hz)))
            ((hvj_cd.of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hr1) hz)))
        rw [hpt x hx, hpt y hy, dist_eq_norm]
        have hre : (iteratedFDeriv ℝ (k + 1) (TauCeti.cauchyTransform gj) x + iteratedFDeriv ℝ (k + 1) vj x) -
              (iteratedFDeriv ℝ (k + 1) (TauCeti.cauchyTransform gj) y + iteratedFDeriv ℝ (k + 1) vj y) =
            (iteratedFDeriv ℝ (k + 1) (TauCeti.cauchyTransform gj) x -
              iteratedFDeriv ℝ (k + 1) (TauCeti.cauchyTransform gj) y) +
            (iteratedFDeriv ℝ (k + 1) vj x - iteratedFDeriv ℝ (k + 1) vj y) := by abel
        rw [hre]
        calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ ≤ ((Cg * (Hg_glob + Mg) : ℝ≥0) : ℝ) * dist x y ^ (1 / 2 : ℝ) +
              (Hv : ℝ) * dist x y ^ (1 / 2 : ℝ) :=
              add_le_add (by simpa [dist_eq_norm] using hCT_H.dist_le hx hy)
                (by simpa [dist_eq_norm] using hHv.dist_le hx hy)
          _ = ((Cg * (Hg_glob + Mg) + Hv : ℝ≥0) : ℝ) * dist x y ^ (1 / 2 : ℝ) := by push_cast; ring
      -- Reconstruct `fderiv ℝ F` from `complexGrad (Fj j)` on `ball 0 r1`.
      have hDF_eq : ∀ z ∈ ball (0 : ℂ) r1,
          fderiv ℝ F z = ∑ j : Fin d,
            (Complex.reCLM.comp (ContinuousLinearMap.mulLeftRight ℝ ℂ (complexGrad (Fj j) z) 1)).smulRight (b j) := by
        intro z hz
        have hFd : DifferentiableAt ℝ F z :=
          (hF_cd.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))).differentiableAt (by simp)
        ext v
        have hFz : fderiv ℝ F z v = ∑ j : Fin d, ⟪b j, fderiv ℝ F z v⟫_ℝ • b j := (b.sum_repr' _).symm
        rw [hFz]
        simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
          ContinuousLinearMap.mulLeftRight_apply, mul_one]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        have hfd (w : ℂ) : fderiv ℝ (Fj j) z w = ⟪b j, fderiv ℝ F z w⟫_ℝ := by
          have h1 := ((innerSL ℝ (b j)).hasFDerivAt.comp z hFd.hasFDerivAt).fderiv
          change fderiv ℝ (innerSL ℝ (b j) ∘ F) z w = _
          rw [h1]; rfl
        have hv : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
        conv_lhs => rw [hv, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        rw [← hfd 1, ← hfd I, complexGrad]
        simp [Complex.mul_re, Complex.mul_im]; ring
      let reconCLM (j : Fin d) : ℂ →L[ℝ] (ℂ →L[ℝ] E) :=
        ((ContinuousLinearMap.smulRightL ℝ ℂ E).flip (b j)).comp
          (((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ) Complex.reCLM).comp
            (ContinuousLinearMap.mulLeftRight ℝ ℂ |>.flip 1))
      have hDF_succ : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) (fderiv ℝ F) (ball (0 : ℂ) r1) :=
        (ContDiffOn.sum fun j _ ↦ (reconCLM j).contDiff.comp_contDiffOn (hstep_j j).1).congr hDF_eq
      have hF_succ : ContDiffOn ℝ ((k + 1 + 1 : ℕ) : ℕ∞ω) F (ball (0 : ℂ) r1) := by
        rw [Nat.cast_succ (R := ℕ∞ω) (k + 1), contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
        exact ⟨fun z hz ↦ (hF_cd.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))).differentiableAt (by simp) |>.differentiableWithinAt,
          by simp, hDF_succ⟩
      choose Hj_s hHj_s using fun j ↦ (hstep_j j).2
      refine ⟨r1, hr1, by linarith, hF_succ, ∑ j : Fin d, ‖reconCLM j‖₊ * Hj_s j, ?_⟩
      have he : iteratedFDeriv ℝ (k + 1 + 1) F =
          (continuousMultilinearCurryRightEquiv' ℝ (k + 1) ℂ E).symm ∘
            iteratedFDeriv ℝ (k + 1) (fderiv ℝ F) :=
        funext fun x ↦ iteratedFDeriv_succ_eq_comp_right
      rw [he]
      refine (LinearIsometryEquiv.isometry _).comp_holderOnWith (HolderOnWith.of_dist_le fun x hx y hy ↦ ?_)
      have hsum_pt (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (r1 / 2)) :
          iteratedFDeriv ℝ (k + 1) (fderiv ℝ F) z =
            ∑ j : Fin d, (reconCLM j).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j)) z) := by
        have hev : fderiv ℝ F =ᶠ[𝓝 z] fun w ↦ ∑ j : Fin d, reconCLM j (complexGrad (Fj j) w) := by
          filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hr1) hz)] with w hw
          exact hDF_eq w hw
        rw [(hev.iteratedFDeriv ℝ (k + 1)).self_of_nhds,
          show (fun w ↦ ∑ j : Fin d, reconCLM j (complexGrad (Fj j) w)) =
              ∑ j : Fin d, (reconCLM j ∘ complexGrad (Fj j)) by ext w; simp,
          iteratedFDeriv_sum_apply fun j _ ↦
            ((reconCLM j).contDiff.comp_contDiffOn (hstep_j j).1).contDiffAt
              (isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hr1) hz))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact (reconCLM j).iteratedFDeriv_comp_left
          ((hstep_j j).1.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hr1) hz))) le_rfl
      rw [hsum_pt x hx, hsum_pt y hy, dist_eq_norm, ← Finset.sum_sub_distrib]
      calc ‖∑ j : Fin d, ((reconCLM j).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j)) x) -
              (reconCLM j).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j)) y))‖
          = ‖∑ j : Fin d, (reconCLM j).compContinuousMultilinearMap
              (iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j)) x - iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j)) y)‖ := by
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            ext m v
            exact DFunLike.congr_fun
              (map_sub (reconCLM j)
                (iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j)) x m)
                (iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j)) y m)).symm v
        _ ≤ ∑ j : Fin d, ‖reconCLM j‖ * ((Hj_s j : ℝ) * dist x y ^ (1 / 2 : ℝ)) := by
            refine ContinuousMultilinearMap.opNorm_le_bound
              (Finset.sum_nonneg fun j _ ↦ by positivity) fun m ↦ ?_
            rw [sum_apply]
            calc ‖∑ j : Fin d, ((reconCLM j).compContinuousMultilinearMap
                    (iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j)) x - iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j)) y)) m‖
                ≤ ∑ j : Fin d, ‖((reconCLM j).compContinuousMultilinearMap
                    (iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j)) x - iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j)) y)) m‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ j : Fin d, ‖reconCLM j‖ * ((Hj_s j : ℝ) * dist x y ^ (1 / 2 : ℝ)) * ∏ i, ‖m i‖ := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  change ‖reconCLM j ((iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j)) x -
                    iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j)) y) m)‖ ≤ _
                  calc ‖reconCLM j ((iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j)) x -
                          iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j)) y) m)‖
                      ≤ ‖reconCLM j‖ * ‖(iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j)) x -
                          iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j)) y) m‖ :=
                        ContinuousLinearMap.le_opNorm _ _
                    _ ≤ ‖reconCLM j‖ * (‖iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j)) x -
                          iteratedFDeriv ℝ (k + 1) (complexGrad (Fj j)) y‖ * ∏ i, ‖m i‖) := by
                        gcongr; exact ContinuousMultilinearMap.le_opNorm _ m
                    _ ≤ ‖reconCLM j‖ * (((Hj_s j : ℝ) * dist x y ^ (1 / 2 : ℝ)) * ∏ i, ‖m i‖) := by
                        gcongr; simpa [dist_eq_norm] using (hHj_s j).dist_le hx hy
                    _ = ‖reconCLM j‖ * ((Hj_s j : ℝ) * dist x y ^ (1 / 2 : ℝ)) * ∏ i, ‖m i‖ := by ring
              _ = (∑ j : Fin d, ‖reconCLM j‖ * ((Hj_s j : ℝ) * dist x y ^ (1 / 2 : ℝ))) * ∏ i, ‖m i‖ :=
                  (Finset.sum_mul _ _ _).symm
        _ = ((∑ j : Fin d, ‖reconCLM j‖₊ * Hj_s j : ℝ≥0) : ℝ) * dist x y ^ (1 / 2 : ℝ) := by
            push_cast; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
  -- Step 8: `ContDiffOn ℝ ∞ F (ball 0 1)` and extend conformality & Eq. (5) to `0` by continuity.
  have hF_cinf_0 : ContDiffAt ℝ ∞ F 0 := by
    rw [contDiffAt_infty]
    intro k
    obtain ⟨r, hr, _, hcd, _⟩ := hboot (k : ℕ)
    exact (hcd.of_le (by norm_cast; omega)).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hF_cinf : ContDiffOn ℝ ∞ F (ball (0 : ℂ) 1) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; exact hF_cinf_0.contDiffWithinAt
    · exact (hsmooth.contDiffAt (((isOpen_ball.inter isClosed_singleton.isOpen_compl)).mem_nhds ⟨hz, hz0⟩)).contDiffWithinAt
  have hseq : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, add_assoc, one_add_one_eq_two] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp h1)
  have hseq_mem (n : ℕ) : ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 \ {0} := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by positivity), div_lt_one (by positivity)]
      linarith
    · exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hDF_c0 : ContinuousAt (fderiv ℝ F) 0 :=
    (hF_cinf_0.fderiv_right (m := 1) (by simp)).continuousAt
  have hF_c0 : ContinuousAt F 0 := hF_cinf_0.continuousAt
  have hΔ_c0 : ContinuousAt (Δ F) 0 :=
    ((hF_cinf.of_le (by simp)).continuousOn_laplacian isOpen_ball).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  refine ⟨hF_cinf, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hz0 : z = 0
    · subst hz0
      have hd1 : Tendsto (fun n : ℕ ↦ fderiv ℝ F ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) 1) atTop (𝓝 (fderiv ℝ F 0 1)) :=
        ((ContinuousLinearMap.apply ℝ E (1 : ℂ)).continuous.continuousAt.comp hDF_c0).tendsto.comp hseq
      have hdI : Tendsto (fun n : ℕ ↦ fderiv ℝ F ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) I) atTop (𝓝 (fderiv ℝ F 0 I)) :=
        ((ContinuousLinearMap.apply ℝ E I).continuous.continuousAt.comp hDF_c0).tendsto.comp hseq
      exact ⟨tendsto_nhds_unique (hd1.norm.congr fun n ↦ hnorm _ (hseq_mem n)) hdI.norm,
        tendsto_nhds_unique ((hd1.inner hdI).congr fun n ↦ horth _ (hseq_mem n)) tendsto_const_nhds⟩
    · exact ⟨hnorm z ⟨hz, hz0⟩, horth z ⟨hz, hz0⟩⟩
  · by_cases hz0 : z = 0
    · subst hz0
      have hFn : Tendsto (fun n : ℕ ↦ F ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (F 0)) := hF_c0.tendsto.comp hseq
      have hd1 : Tendsto (fun n : ℕ ↦ fderiv ℝ F ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) 1) atTop (𝓝 (fderiv ℝ F 0 1)) :=
        ((ContinuousLinearMap.apply ℝ E (1 : ℂ)).continuous.continuousAt.comp hDF_c0).tendsto.comp hseq
      have hdI : Tendsto (fun n : ℕ ↦ fderiv ℝ F ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) I) atTop (𝓝 (fderiv ℝ F 0 I)) :=
        ((ContinuousLinearMap.apply ℝ E I).continuous.continuousAt.comp hDF_c0).tendsto.comp hseq
      have hΔn : Tendsto (fun n : ℕ ↦ Δ F ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (Δ F 0)) := hΔ_c0.tendsto.comp hseq
      have hlhs : Tendsto (fun n : ℕ ↦ Δ F ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) +
          (1 / 2 : ℝ) • (‖fderiv ℝ F ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) 1‖ ^ 2 • F ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) -
            ⟪F ((1 / ((n : ℝ) + 2) : ℝ) : ℂ), fderiv ℝ F ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) 1⟫_ℝ •
              fderiv ℝ F ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) 1 -
            ⟪F ((1 / ((n : ℝ) + 2) : ℝ) : ℂ), fderiv ℝ F ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) I⟫_ℝ •
              fderiv ℝ F ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) I))
          atTop (𝓝 (Δ F 0 + (1 / 2 : ℝ) • (‖fderiv ℝ F 0 1‖ ^ 2 • F 0 -
            ⟪F 0, fderiv ℝ F 0 1⟫_ℝ • fderiv ℝ F 0 1 -
            ⟪F 0, fderiv ℝ F 0 I⟫_ℝ • fderiv ℝ F 0 I))) :=
        hΔn.add ((((hd1.norm.pow 2).smul hFn).sub ((hFn.inner hd1).smul hd1)).sub ((hFn.inner hdI).smul hdI)
          |>.const_smul (1 / 2 : ℝ))
      exact tendsto_nhds_unique hlhs (tendsto_const_nhds.congr fun n ↦ (hpde _ (hseq_mem n)).symm)
    · exact hpde z ⟨hz, hz0⟩

end MainTheorem

end LeanGeometry.Ilmanen1995

