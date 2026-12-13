module

public import LeanGeometry.Ilmanen1995.GaussianExhaustion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Initial Gaussian budget and local unweighted dissipation -/

namespace LeanGeometry.Ilmanen1995

open Huisken1990 MeasureTheory Set
open scoped ENNReal

variable {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E]

/-- At a fixed time the unnormalized Gaussian is the two-dimensional
kernel multiplied by its normalization denominator. The area ratio is
only required at this time and only at the given center. -/
public theorem lintegral_backwardGaussian_zero_le_of_area_ratio
    (μ : Measure M) (F : M → E) (hF : Measurable F) (y : E)
    {a T D : ℝ} (ha : a < T) (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, μ {x | ‖F x - y‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2)) :
    (∫⁻ x, ENNReal.ofReal (backwardGaussian 0 T (F x - y) a) ∂μ) ≤
      ENNReal.ofReal (4 * Real.pi * (T - a) * D) := by
  have hMap (q : ℝ) (hq : 0 < q) :
      μ.map F (Metric.ball y q) ≤ ENNReal.ofReal (D * Real.pi * q ^ 2) := by
    rw [Measure.map_apply hF Metric.isOpen_ball.measurableSet,
      show F ⁻¹' Metric.ball y q = {x | ‖F x - y‖ < q} from
        Set.ext fun x ↦ by simp [Metric.mem_ball, dist_eq_norm]]
    exact hInitial q hq
  have h := lintegral_backwardGaussian_two_le_of_area_ratio (μ.map F) y ha hD hMap
  have hdim : -(((2 : ℕ) : ℝ) / 2) = -1 := by norm_num
  have hm : Measurable (fun z : E ↦ ENNReal.ofReal (backwardGaussian 2 T (z - y) a)) := by
    exact ((measurable_backwardGaussian_two T (P := E) (measurable_snd.sub_const y)).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [lintegral_map hm hF] at h
  have hc : 0 < 4 * Real.pi * (T - a) := mul_pos (by positivity) (sub_pos.mpr ha)
  have hEq (z : E) : backwardGaussian 0 T z a =
      (4 * Real.pi * (T - a)) * backwardGaussian 2 T z a := by
    simp only [backwardGaussian, hdim, Real.rpow_neg_one, Nat.cast_zero, zero_div,
      neg_zero, Real.rpow_zero, one_mul, mul_inv_cancel_left₀ hc.ne']
  simp_rw [hEq, ENNReal.ofReal_mul hc.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right h _

omit [MeasurableSpace E] [BorelSpace E] in
private theorem particle_weight_ball_control (z v : E) {s b T R : ℝ}
    (hs : s ≤ b) (hb : b < T) (hz : ‖z‖ < R) :
    ‖v‖ ^ 2 ≤ 2 * Real.exp (R ^ 2 / (4 * (T - b))) *
      (backwardGaussian 0 T z s * ‖v‖ ^ 2 / 2) := by
  have hdiv : ‖z‖ ^ 2 / (4 * (T - s)) ≤ R ^ 2 / (4 * (T - b)) := by
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by norm_num)
      (sub_pos.mpr hb)) (mul_le_mul_of_nonneg_left (sub_le_sub_left hs T)
        (by norm_num : (0 : ℝ) ≤ 4))).trans ?_
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz.le 2)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hb.le))
  have h := Real.one_le_exp_iff.mpr (sub_nonneg.mpr hdiv)
  rw [sub_eq_add_neg, Real.exp_add, ← neg_div] at h
  simp only [backwardGaussian, Nat.cast_zero, zero_div, neg_zero, Real.rpow_zero, one_mul]
  calc
    _ ≤ _ := le_mul_of_one_le_left (sq_nonneg ‖v‖) h
    _ = _ := by ring

/-- On the fixed cylinder the particle weight has a positive uniform
lower bound. A finite weighted velocity budget therefore gives finite
unweighted velocity energy on the open spatial ball. -/
public theorem lintegral_ball_velocity_sq_lt_top_of_particle_gaussian
    (μ : ℝ → Measure M) (F V : ℝ × M → E) (hF : Measurable F) (y : E) (R : ℝ)
    {a b T : ℝ} (hb : b < T)
    (hBudget : (∫⁻ s in Ioc a b, ∫⁻ x, ENNReal.ofReal
      (backwardGaussian 0 T (F (s,x)-y) s * ‖V (s,x)‖ ^ 2 / 2) ∂(μ s)) < ⊤) :
    (∫⁻ s in Ioc a b, ∫⁻ x in (fun z ↦ F (s,z)) ⁻¹' Metric.ball y R,
      ENNReal.ofReal (‖V (s,x)‖ ^ 2) ∂(μ s)) < ⊤ := by
  let C := 2 * Real.exp (R ^ 2 / (4 * (T - b)))
  have hC : 0 ≤ C := by unfold C; positivity
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) hBudget)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioc
  intro s hs
  let U := (fun z ↦ F (s,z)) ⁻¹' Metric.ball y R
  have hm : Measurable (fun z ↦ F (s,z)) := hF.comp (measurable_const.prodMk measurable_id)
  have hU : MeasurableSet U := hm Metric.isOpen_ball.measurableSet
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (setLIntegral_le_lintegral U _)
  apply setLIntegral_mono' hU
  intro x hx
  have hz : ‖F (s,x) - y‖ < R := by
    simpa only [U, mem_preimage, Metric.mem_ball, dist_eq_norm] using hx
  rw [← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (particle_weight_ball_control _ _ hs.2 hb hz)

end LeanGeometry.Ilmanen1995
