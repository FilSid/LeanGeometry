module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Radial profiles for annular interpolation

The inner profile has an extra factor (a/t)^m. It keeps the constants
uniform even when the inner radius is arbitrarily small. The missing
weight is placed on a Poincaré center of the outer boundary data.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set

/-- Weight of the inner datum. -/
@[expose] def dlsInnerWeight (m : ℕ) (a R t : ℝ) : ℝ :=
  (R-t)/(R-a) * (a/t)^m

/-- Weight of the outer datum. -/
@[expose] def dlsOuterWeight (a R t : ℝ) : ℝ := (t-a)/(R-a)

/-- The common radial majorant has mass twice the relative thickness. -/
@[expose] def dlsShellWeight (a R t : ℝ) : ℝ := a/t^2 + 1/R

variable {m : ℕ} {a R t : ℝ}

theorem dls_shellWeight_integral (ha : 0 < a) (hR : a < R) :
    (∫ t in Ioo a R, dlsShellWeight a R t) = 2 * (R-a) / R := by
  let F (t : ℝ) := t / R - a / t
  have hpos := ha.trans hR
  have hd (t : ℝ) (ht : t ∈ uIcc a R) : HasDerivAt F (dlsShellWeight a R t) t := by
    rw [uIcc_of_le hR.le] at ht
    have hn := (ha.trans_le ht.1).ne'
    have h := ((hasDerivAt_id' t).div_const R).sub
      ((hasDerivAt_const t a).div (hasDerivAt_id' t) hn)
    convert h using 1
    unfold dlsShellWeight
    ring
  have hc : ContinuousOn (dlsShellWeight a R) (uIcc a R) := by
    rw [uIcc_of_le hR.le]
    exact (continuousOn_const.div (continuousOn_id.pow 2)
      (fun y (ht : y ∈ Icc a R) => pow_ne_zero _ (ha.trans_le ht.1).ne')).add continuousOn_const
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  unfold F
  field_simp
  ring

theorem dls_innerWeight_deriv (hm : 2 ≤ m) (a R : ℝ) (ht : 0 < t) :
    HasDerivAt (dlsInnerWeight m a R)
      (-(a/t)^m / (R-a) - m * (dlsInnerWeight m a R t / t)) t := by
  have h := (((hasDerivAt_id' t).const_sub R).div_const (R-a)).mul
    (((hasDerivAt_const t a).div (hasDerivAt_id' t) ht.ne').fun_pow m)
  convert h using 1
  · rfl
  unfold dlsInnerWeight
  simp only [Pi.div_apply]
  rw [show (a/t)^m = (a/t)^(m-1)*(a/t) by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  ring

theorem dls_outerWeight_deriv (a R t : ℝ) :
    HasDerivAt (dlsOuterWeight a R) (1/(R-a)) t :=
  ((hasDerivAt_id' t).sub_const a).div_const (R-a)

private theorem inner_bound (hm : 2 ≤ m) (ha : 0 < a) (hl : a ≤ t) (hr : t ≤ R)
    (hR : a < R) :
    t^(m-1) * (dlsInnerWeight m a R t / t)^2 ≤ dlsShellWeight a R t * a^(m-2) := by
  have ht := ha.trans_le hl
  have hw := sub_pos.mpr hR
  have hq : 0 ≤ a/t := by positivity
  have hq' : a/t ≤ 1 := (div_le_one ht).mpr hl
  have hA : 0 ≤ dlsInnerWeight m a R t :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hr) hw.le) (by positivity)
  have hA' : dlsInnerWeight m a R t ≤ (a/t)^m :=
    mul_le_of_le_one_left (by positivity) ((div_le_one hw).mpr (sub_le_sub_left hl _))
  have hsq : (dlsInnerWeight m a R t)^2 ≤ (a/t)^(m-1) := by
    refine (show (dlsInnerWeight m a R t)^2 ≤ dlsInnerWeight m a R t from
      (pow_two _).trans_le (mul_le_of_le_one_left hA (hA'.trans (pow_le_one₀ hq hq')))).trans (hA'.trans ?_)
    exact pow_le_pow_of_le_one hq hq' (Nat.sub_le _ _)
  rw [div_pow]
  calc
    _ ≤ t^(m-1) * ((a/t)^(m-1) / t^2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq (sq_nonneg _)) (by positivity)
    _ = a/t^2 * a^(m-2) := by
      rw [div_pow,show a^(m-1) = a^(m-2)*a by rw [← pow_succ,show m-2+1=m-1 by omega]]
      field_simp
    _ ≤ _ := by
      have hpos := ha.trans hR
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

private theorem outer_bound (hm : 2 ≤ m) (ha : 0 < a) (hl : a ≤ t) (hr : t ≤ R)
    (hR : a < R) :
    t^(m-1) * (dlsOuterWeight a R t / t)^2 ≤ dlsShellWeight a R t * R^(m-2) := by
  have ht := ha.trans_le hl
  have hpos := ha.trans hR
  have hw := sub_pos.mpr hR
  have hl' : 0 ≤ dlsOuterWeight a R t := div_nonneg (sub_nonneg.mpr hl) hw.le
  have hh : dlsOuterWeight a R t / t ≤ 1/R := by
    unfold dlsOuterWeight
    field_simp
    nlinarith
  calc
    _ ≤ R^(m-1) * (1/R)^2 := by
      gcongr
    _ = 1/R * R^(m-2) := by
      rw [show R^(m-1) = R^(m-2)*R by rw [← pow_succ,show m-2+1=m-1 by omega]]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)


private theorem derivative_bound (hm : 2 ≤ m) (ha : 0 < a) (hl : a ≤ t) (hr : t ≤ R)
    (hR : a < R) {z k : ℝ} (hk : (m:ℝ) ≤ k) (hz : |z| ≤ k / R) :
    t^(m-1) * (z - m * (dlsInnerWeight m a R t / t))^2 ≤
      4 * k^2 * (dlsShellWeight a R t * R^(m-2)) := by
  have ht := ha.trans_le hl
  have hpos := ha.trans hR
  have hκ : 0 ≤ dlsShellWeight a R t := by unfold dlsShellWeight; positivity
  let v := dlsInnerWeight m a R t / t
  have hv : t^(m-1) * v^2 ≤ dlsShellWeight a R t * R^(m-2) :=
    (inner_bound hm ha hl hr hR).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ha.le hR.le _) hκ)
  have h₁ : t^(m-1) * z^2 ≤ k^2 * (dlsShellWeight a R t * R^(m-2)) := by
    calc
      _ ≤ R^(m-1) * (k/R)^2 :=
        mul_le_mul (pow_le_pow_left₀ ht.le hr _) (sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2)
          (sq_nonneg _) (by positivity)
      _ = k^2 * (1/R * R^(m-2)) := by
        rw [show R^(m-1) = R^(m-2)*R by rw [← pow_succ,show m-2+1=m-1 by omega]]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
        (sq_nonneg _)
  have h₂ : t^(m-1) * (m * v)^2 ≤ k^2 * (dlsShellWeight a R t * R^(m-2)) := by
    rw [mul_pow,mul_left_comm]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hk _) hv (by positivity) (sq_nonneg _)
  have h₃ : (z - m * v)^2 ≤ 2 * (z^2 + (m*v)^2) := by
    nlinarith [sq_nonneg (z + m*v)]
  refine (mul_le_mul_of_nonneg_left h₃ (show 0 ≤ t^(m-1) by positivity)).trans ?_
  linarith only [h₁,h₂]

set_option maxHeartbeats 500000 in
/-- Uniform estimates on the tangential coefficients, the derivative of the
inner coefficient, and the derivative of the sum of both coefficients. -/
theorem dls_blend_profile_bounds (hm : 2 ≤ m) (ha : 0 < a) (ht : t ∈ Ioo a R) :
    let A := dlsInnerWeight m a R t
    let B := dlsOuterWeight a R t
    let D := -(a/t)^m / (R-a) - m * (A/t)
    let W := dlsShellWeight a R t
    t^(m-1) * (A/t)^2 ≤ W * a^(m-2) ∧
    t^(m-1) * (B/t)^2 ≤ W * R^(m-2) ∧
    t^(m-1) * D^2 ≤ 4 * ((m:ℝ) * (R/(R-a)))^2 * (W * R^(m-2)) ∧
    t^(m-1) * (D + 1/(R-a))^2 ≤ 4 * (m:ℝ)^2 * (W * R^(m-2)) := by
  have hR := ht.1.trans ht.2
  have ht0 := ha.trans ht.1
  have hr := ha.trans hR
  have hw := sub_pos.mpr hR
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hq : (a/t)^m ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one ht0).mpr ht.1.le)
  refine ⟨inner_bound hm ha ht.1.le ht.2.le hR, outer_bound hm ha ht.1.le ht.2.le hR,
    derivative_bound hm ha ht.1.le ht.2.le hR ?_ ?_,?_⟩
  · exact le_mul_of_one_le_right (by positivity) ((one_le_div hw).mpr (sub_le_self _ ha.le))
  · rw [abs_div,abs_neg,abs_of_nonneg (show 0 ≤ (a/t)^m by positivity),abs_of_pos hw,
      ← mul_div_assoc,div_right_comm, mul_div_cancel_right₀ _ hr.ne']
    exact div_le_div_of_nonneg_right (hq.trans hm') hw.le
  rw [show -(a/t)^m / (R-a) - m * (dlsInnerWeight m a R t / t) + 1/(R-a) =
      (1-(a/t)^m)/(R-a) - m * (dlsInnerWeight m a R t / t) by ring]
  refine derivative_bound hm ha ht.1.le ht.2.le hR le_rfl ?_
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hq) hw.le),div_le_iff₀ hw]
  have hpow := one_add_mul_le_pow (a := a/R-1) (by linarith [show 0 ≤ a/R by positivity]) m
  rw [add_sub_cancel] at hpow
  have hmono : (a/R)^m ≤ (a/t)^m := by gcongr; exact ht.2.le
  rw [show (m:ℝ)/R*(R-a) = -(m*(a/R-1)) by field_simp; ring]
  linarith

end LeanGeometry.QValued
