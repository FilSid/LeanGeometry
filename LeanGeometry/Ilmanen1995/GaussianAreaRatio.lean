module

public import LeanGeometry.Huisken1990.Gaussian
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Initial area ratios control the two-dimensional backward Gaussian -/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Set
open scoped ENNReal

private theorem lintegral_neg_log_Ioc :
    (∫⁻ u : ℝ in Ioc 0 1, ENNReal.ofReal (-Real.log u)) = 1 := by
  have hi : IntegrableOn (fun u ↦ -Real.log u) (Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      intervalIntegral.intervalIntegrable_log'.neg
  have hp : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun u ↦ -Real.log u :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦
      neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_neg,
    integral_log_from_zero]
  simp

/-- A centered open-ball area ratio controls every backward Gaussian at the
same center. The source measure may have infinite total mass. The strict
superlevel sets of the unnormalized exponential are open balls, so the
layer-cake computation uses exactly the given ratio and no boundary hypothesis. -/
public theorem lintegral_backwardGaussian_two_le_of_area_ratio
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (y : E) {t t₀ D : ℝ} (ht : t < t₀) (hD : 0 ≤ D)
    (hArea : ∀ r > 0, μ (Metric.ball y r) ≤ ENNReal.ofReal (D * Real.pi * r ^ 2)) :
    (∫⁻ x, ENNReal.ofReal (Huisken1990.backwardGaussian 2 t₀ (x - y) t) ∂μ) ≤
      ENNReal.ofReal D := by
  let q := 4 * (t₀ - t)
  let c := 4 * Real.pi * (t₀ - t)
  have hq : 0 < q := by unfold q; exact mul_pos (by norm_num) (sub_pos.mpr ht)
  have hc : 0 < c := by unfold c; exact mul_pos (by positivity) (sub_pos.mpr ht)
  let f : E → ℝ := fun x ↦ Real.exp (-‖x - y‖ ^ 2 / q)
  have hf (x : E) : f x ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hq.le)
  have hLayer : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (c * D) := by
    have hm : Measurable f := by unfold f; fun_prop
    rw [lintegral_eq_lintegral_meas_lt μ (f := f)
      (.of_forall fun x ↦ (Real.exp_pos _).le) hm.aemeasurable]
    calc
      _ ≤ ∫⁻ u in Ioi (0 : ℝ), (Ioc (0 : ℝ) 1).indicator
          (fun v ↦ ENNReal.ofReal (c * D) * ENNReal.ofReal (-Real.log v)) u := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro u hu
        by_cases hu₁ : u < 1
        · have hneg : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu hu₁)
          have hpos := mul_pos hq hneg
          have hsub : {x | u < f x} ⊆ Metric.ball y (Real.sqrt (q * -Real.log u)) := by
            intro x hx
            rw [Metric.mem_ball, dist_eq_norm, Real.lt_sqrt (norm_nonneg _)]
            have hlog := (lt_div_iff₀ hq).mp ((Real.log_lt_iff_lt_exp hu).mpr
              (show u < Real.exp (-‖x - y‖ ^ 2 / q) from hx))
            linarith
          rw [indicator_of_mem (show u ∈ Ioc (0 : ℝ) 1 from ⟨hu, hu₁.le⟩),
            ← ENNReal.ofReal_mul (mul_nonneg hc.le hD)]
          refine (measure_mono hsub).trans ((hArea _ (Real.sqrt_pos.mpr hpos)).trans ?_)
          rw [Real.sq_sqrt hpos.le]
          apply le_of_eq
          congr 1
          dsimp [c, q]
          ring
        · have he : {x | u < f x} = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun x hx ↦ hu₁ (lt_of_lt_of_le hx (hf x))
          rw [he, measure_empty]
          exact zero_le
      _ = _ := by
        rw [setLIntegral_indicator measurableSet_Ioc,
          inter_eq_left.mpr (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from fun _ hu ↦ hu.1),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_neg_log_Ioc, mul_one]
  have hdim : -(((2 : ℕ) : ℝ) / 2) = -1 := by norm_num
  simp only [Huisken1990.backwardGaussian, hdim, Real.rpow_neg_one]
  change (∫⁻ x, ENNReal.ofReal (c⁻¹ * f x) ∂μ) ≤ _
  simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hLayer (ENNReal.ofReal c⁻¹)).trans ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel_left₀ hc.ne']

end LeanGeometry.Ilmanen1995
