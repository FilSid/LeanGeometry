module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A smooth tilt and the limit of the weighted variance inequality

The integrated potential is large enough to dominate the rescaled
potential after adding a single exponentially decaying term. This gives
a common integrable majorant for each moment, even on a noncompact space.
-/

public section
namespace LeanGeometry
open Filter MeasureTheory Real Set Topology

/-- Along an orbit let P be the unscaled potential. After multiplication
by a the metric primitive dominates 1 − exp(−2as) times the potential at s. -/
theorem rescaled_potential_le_primitive {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    {P : ℝ → ℝ} (hp : Continuous P) (hm : Antitone (fun t ↦ exp (-2 * a * t) * P t)) :
    (1 - exp (-2 * a * s)) * (exp (-2 * a * s) * P s) ≤
      a * (2 * exp (-2 * a * s) * ∫ t in 0..s, P t) := by
  let c := exp (-2 * a * s) * P s
  have hcost : Continuous (fun t : ℝ ↦ exp (2 * a * t) * c) := by fun_prop
  have hbound (t : ℝ) (ht : t ∈ Icc 0 s) : exp (2 * a * t) * c ≤ P t := by
    have h := mul_le_mul_of_nonneg_left (hm ht.2) (exp_pos (2 * a * t)).le
    change exp (2 * a * t) * c ≤ exp (2 * a * t) * (exp (-2 * a * t) * P t) at h
    rw [← mul_assoc _ (exp (-2 * a * t)), ← exp_add, show 2 * a * t + -2 * a * t = 0 by ring,
      exp_zero, one_mul] at h
    exact h
  have h := intervalIntegral.integral_mono_on hs (hcost.intervalIntegrable (μ := volume) _ _)
    (hp.intervalIntegrable _ _) hbound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * exp (-2 * a * s))) ha.le)
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_left exp (mul_pos zero_lt_two ha).ne',
    integral_exp, smul_eq_mul, mul_zero, exp_zero]
  apply le_of_eq
  rw [show -2 * a * s = -(2 * a * s) by ring, exp_neg]
  unfold c
  rw [show -2 * a * s = -(2 * a * s) by ring, exp_neg]
  field_simp

private theorem moment_le_half_tilt {v g y z : ℝ} (hv : 0 < v) (hn : 0 ≤ g)
    (hy : g ≤ y) (hz : y ≤ z) (k : ℕ) :
    ‖y ^ k * exp (-v * z)‖ ≤
      ((k.factorial : ℝ) / (v / 2) ^ k) * exp (-(v / 2) * g) := by
  have hy' := hn.trans hy
  have hz' := hy'.trans hz
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h : y ^ k ≤ ((k.factorial : ℝ) / (v / 2) ^ k) * exp (v / 2 * y) := by
    have hb := Real.pow_div_factorial_le_exp _ (show 0 ≤ v / 2 * y by positivity) k
    rw [mul_pow, div_le_iff₀ (by positivity)] at hb
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm (y ^ k),
      mul_comm (k.factorial : ℝ)]
    exact hb
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hy hv.le, mul_le_mul_of_nonneg_left hz hv.le]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : X → ℝ}

/-- Exponential integrability at half the rate controls all polynomial
moments at the full rate. -/
theorem integrable_pow_mul_exp_neg_of_half {v : ℝ} (hv : 0 < v) (hg : Measurable G)
    (hn : ∀ x, 0 ≤ G x) (hi : Integrable (fun x ↦ exp (-(v / 2) * G x)) μ) (k : ℕ) :
    Integrable (fun x ↦ G x ^ k * exp (-v * G x)) μ := by
  refine (hi.const_mul ((k.factorial : ℝ) / (v / 2) ^ k)).mono'
    (((hg.pow_const k).mul (hg.const_mul (-v)).exp).aestronglyMeasurable) ?_
  exact ae_of_all _ fun x ↦ moment_le_half_tilt hv (hn x) le_rfl le_rfl k

private theorem tendsto_tilted_moment {S M : ℝ → X → ℝ} {v : ℝ}
    (hv : 0 < v) (hn : ∀ x, 0 ≤ G x)
    (hi : Integrable (fun x ↦ exp (-(v / 2) * G x)) μ)
    (hb : ∀ᶠ s in atTop, Measurable (S s) ∧ Measurable (M s) ∧
      ∀ x, G x ≤ S s x ∧ S s x ≤ M s x)
    (hS : ∀ x, Tendsto (fun s ↦ S s x) atTop (𝓝 (G x)))
    (hM : ∀ x, Tendsto (fun s ↦ M s x) atTop (𝓝 (G x))) (k : ℕ) :
    Tendsto (fun s ↦ ∫ x, S s x ^ k * exp (-v * M s x) ∂μ) atTop
      (𝓝 (∫ x, G x ^ k * exp (-v * G x) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ((k.factorial : ℝ) / (v / 2) ^ k) * exp (-(v / 2) * G x)) ?_ ?_
    (hi.const_mul _) ?_
  · filter_upwards [hb] with s hs
    exact ((hs.1.pow_const k).mul (hs.2.1.const_mul (-v)).exp).aestronglyMeasurable
  · filter_upwards [hb] with s hs
    exact ae_of_all _ fun x ↦ moment_le_half_tilt hv (hn x) (hs.2.2 x).1 (hs.2.2 x).2 k
  exact ae_of_all _ fun x ↦ ((hS x).pow k).mul
    ((Real.continuous_exp.tendsto _).comp ((hM x).const_mul (-v)))

/-- Pass an unnormalized weighted variance estimate to the limiting
potential using a common exponential bound. S is the observable and
M is the potential in the weight. -/
theorem rescaled_potential_variance {S M : ℝ → X → ℝ} {v : ℝ}
    (hv : 0 < v) (hn : ∀ x, 0 ≤ G x)
    (hi : Integrable (fun x ↦ exp (-(v / 2) * G x)) μ)
    (hb : ∀ᶠ s in atTop, Measurable (S s) ∧ Measurable (M s) ∧
      ∀ x, G x ≤ S s x ∧ S s x ≤ M s x)
    (hS : ∀ x, Tendsto (fun s ↦ S s x) atTop (𝓝 (G x)))
    (hM : ∀ x, Tendsto (fun s ↦ M s x) atTop (𝓝 (G x)))
    (hvar : ∀ᶠ s in atTop, v * ((∫ x, exp (-v * M s x) ∂μ) *
        (∫ x, S s x ^ 2 * exp (-v * M s x) ∂μ) -
        (∫ x, S s x * exp (-v * M s x) ∂μ) ^ 2) ≤
        (∫ x, exp (-v * M s x) ∂μ) * ∫ x, S s x * exp (-v * M s x) ∂μ) :
    v * ((∫ x, exp (-v * G x) ∂μ) * (∫ x, G x ^ 2 * exp (-v * G x) ∂μ) -
        (∫ x, G x * exp (-v * G x) ∂μ) ^ 2) ≤
      (∫ x, exp (-v * G x) ∂μ) * ∫ x, G x * exp (-v * G x) ∂μ := by
  have h := tendsto_tilted_moment hv hn hi hb hS hM
  have h₀ := h 0
  have h₁ := h 1
  simp only [pow_zero, one_mul] at h₀
  simp only [pow_one] at h₁
  exact le_of_tendsto_of_tendsto (((h₀.mul (h 2)).sub (h₁.pow 2)).const_mul v) (h₀.mul h₁) hvar

end LeanGeometry
