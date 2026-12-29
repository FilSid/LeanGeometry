module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Shrinking kernels acting on translation increments

The estimate used for both the mollifier and the first-order Friedrichs commutator.
A continuous two-variable kernel may vary arbitrarily in the base point as long
as it is bounded by the normalized dilates of a fixed compactly supported weight.
-/

public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace DiracSmoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {w : E → ℝ} {r : ℝ}

/-- Rescale a kernel at radius `r`, preserving its integral for positive radii. -/
@[expose] def dilateKernel (r : ℝ) (w : E → ℝ) (z : E) : ℝ :=
  (r ^ Module.finrank ℝ E)⁻¹ * w (r⁻¹ • z)

omit [FiniteDimensional ℝ E] in
/-- Smoothness is preserved by rescaling. -/
theorem contDiff_dilateKernel {n : ℕ∞} (hw : ContDiff ℝ n w) (r : ℝ) :
    ContDiff ℝ n (dilateKernel r w) :=
  contDiff_const.mul (hw.comp (contDiff_const.smul contDiff_id))

omit [FiniteDimensional ℝ E] in
/-- Compact support is preserved by nonzero rescaling. -/
theorem hasCompactSupport_dilateKernel (hw : HasCompactSupport w) (hr : r ≠ 0) :
    HasCompactSupport (dilateKernel r w) :=
  (hw.comp_smul (inv_ne_zero hr)).mul_left

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The Haar normalization of a rescaled kernel. -/
theorem integral_dilateKernel (w : E → ℝ) (hr : 0 < r) :
    ∫ z, dilateKernel r w z ∂μ = ∫ z, w z ∂μ := by
  unfold dilateKernel
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg μ w hr.le, smul_eq_mul,
    inv_mul_cancel_left₀ (pow_ne_zero _ hr.ne')]

private theorem lintegral_dilateKernel (hw : Continuous w) (hwc : HasCompactSupport w)
    (hr : 0 < r) :
    ∫⁻ z, ‖dilateKernel r w z‖ₑ ∂μ = ENNReal.ofReal (∫ z, ‖w z‖ ∂μ) := by
  have hrc : Continuous (dilateKernel r w) :=
    continuous_const.mul (hw.comp (continuous_const.smul continuous_id))
  rw [← ofReal_integral_norm_eq_lintegral_eNorm
    (hrc.integrable_of_hasCompactSupport (hasCompactSupport_dilateKernel hwc hr.ne'))]
  have hnorm : (fun z ↦ ‖dilateKernel r w z‖) = dilateKernel r (fun z ↦ ‖w z‖) := by
    ext z
    rw [dilateKernel, norm_mul, Real.norm_of_nonneg (by positivity)]
    rfl
  rw [hnorm, integral_dilateKernel _ hr]

omit [BorelSpace E] in
private theorem eLpNorm_integral_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {F : E → E → ℂ} (hF : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ))
    (hFx : ∀ z, AEStronglyMeasurable (fun x ↦ F x z) μ) :
    eLpNorm (fun x ↦ ∫ z, F x z ∂μ) p μ ≤ ∫⁻ z, eLpNorm (fun x ↦ F x z) p μ ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have hmeas : AEStronglyMeasurable (fun x ↦ ∫ z, F x z ∂μ) μ :=
    hF.integral_prod_right'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hmeas]
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' (hFx _)]
  refine le_trans ?_ (TauCeti.lintegral_Lp_lintegral_le
    (f := fun x z ↦ ‖F x z‖ₑ) hF.eNorm hr)
  have : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  gcongr with x
  exact eNorm_integral_le_lintegral_eNorm _

/-- An integral of translation increments tends to zero in `Lᵖ` if its kernel is
dominated uniformly in the base point by dilates of a compactly supported weight. -/
theorem tendsto_eLpNorm_integral_mul_translate_sub {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {u : E → ℂ} (hu : MemLp u p μ) (hw : Continuous w) (hwc : HasCompactSupport w)
    {R : ℝ → E → E → ℂ} (hR : ∀ r > 0, Continuous (Function.uncurry (R r)))
    (hbound : ∀ r > 0, ∀ x z, ‖R r x z‖ ≤ ‖dilateKernel r w z‖) :
    Tendsto (fun r ↦ eLpNorm (fun x ↦ ∫ z, R r x z * (u (x - z) - u x) ∂μ) p μ)
      (𝓝[>] 0) (𝓝 0) := by
  let C := ENNReal.ofReal (∫ z, ‖w z‖ ∂μ)
  have hC : Tendsto (fun b : ℝ≥0∞ ↦ C * b) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (ENNReal.Tendsto.const_mul (a := C) (tendsto_id.mono_left nhdsWithin_le_nhds)
        (Or.inr ENNReal.ofReal_ne_top) :
        Tendsto (fun b : ℝ≥0∞ ↦ C * b) (𝓝[>] 0) (𝓝 (C * 0)))
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  obtain ⟨b, hb, hbC, hbtop⟩ :=
    (eventually_mem_nhdsWithin.and ((ENNReal.tendsto_nhds_zero.mp hC ε hε).and
      ((eventually_lt_nhds (show (0 : ℝ≥0∞) < ∞ by simp)).filter_mono nhdsWithin_le_nhds))).exists
  have hsmall : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z ∈ tsupport w,
      eLpNorm (fun x ↦ u (x + -(r • z)) - u x) p μ ≤ b := by
    refine hwc.isCompact.eventually_forall_of_forall_eventually fun z _ ↦ ?_
    have ht : Tendsto (fun q : ℝ × E ↦ -(q.1 • q.2)) (𝓝 (0, z)) (𝓝 0) := by
      simpa using! (continuous_fst.smul continuous_snd).neg.tendsto ((0 : ℝ), z)
    exact ht.eventually (ENNReal.tendsto_nhds_zero.mp
      (hu.tendsto_eLpNorm_comp_add_sub hp hp') b hb)
  filter_upwards [self_mem_nhdsWithin, hsmall.filter_mono nhdsWithin_le_nhds] with r hr htr
  change 0 < r at hr
  let F := fun x z ↦ R r x z * (u (x - z) - u x)
  have hF : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) :=
    (hR r hr).aestronglyMeasurable.mul ((hu.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub μ μ)).sub hu.aestronglyMeasurable.comp_fst)
  have hFx (z : E) : AEStronglyMeasurable (fun x ↦ F x z) μ :=
    ((hR r hr).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.mul
      ((hu.aestronglyMeasurable.comp_measurePreserving (measurePreserving_sub_right μ z)).sub
        hu.aestronglyMeasurable)
  refine (eLpNorm_integral_le hp hp' hF hFx).trans ?_
  calc
    _ ≤ ∫⁻ z, ‖dilateKernel r w z‖ₑ * b ∂μ := by
      refine lintegral_mono fun z ↦ ?_
      calc
        _ ≤ eLpNorm (dilateKernel r w z • (fun x ↦ u (x - z) - u x)) p μ := by
          refine eLpNorm_mono (hFx z) fun x ↦ ?_
          simp only [F, Pi.smul_apply, norm_mul, norm_smul]
          exact mul_le_mul_of_nonneg_right (hbound r hr x z) (norm_nonneg _)
        _ ≤ _ := by
          rw [eLpNorm_const_smul]
          by_cases hz : w (r⁻¹ • z) = 0
          · simp [dilateKernel, hz]
          have hs := htr (r⁻¹ • z) (subset_tsupport w hz)
          rw [smul_inv_smul₀ hr.ne'] at hs
          simp only [sub_eq_add_neg]
          exact mul_le_mul_right hs _
    _ ≤ ε := by
      rw [lintegral_mul_const' _ _ (ne_of_lt hbtop), lintegral_dilateKernel hw hwc hr]
      exact hbC

end DiracSmoothing
