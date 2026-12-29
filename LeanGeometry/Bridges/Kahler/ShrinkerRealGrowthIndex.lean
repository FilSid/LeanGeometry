module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import LeanGeometry.Analysis.TransitionBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sharp leading coefficient in the index estimate

For a positive function F with (F′)² ≤ 2 a F, the normalized radius
R = √(2 F / a) is 1-Lipschitz. The weighted index inequality gives the
complementary bound on the length L by R(0) + R(L) plus a constant
depending only on a and the number of transverse fields.
-/

public section
namespace LeanGeometry.Kahler

open Set MeasureTheory Real
open scoped ContDiff

private theorem normalized_radius_bounds {F D : ℝ → ℝ} {a L : ℝ} (ha : 0 < a)
    (hF : ∀ s ∈ Icc 0 L, HasDerivAt F (D s) s)
    (hp : ∀ s ∈ Icc 0 L, 0 < F s)
    (hb : ∀ s ∈ Icc 0 L, (D s) ^ 2 ≤ 2 * a * F s) :
    (∀ s ∈ Icc 0 L, |D s| ≤ a * √(2 * F s / a)) ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ L →
        |√(2 * F y / a) - √(2 * F x / a)| ≤ y - x := by
  have hd (s : ℝ) (hs : s ∈ Icc 0 L) : |D s| ≤ a * √(2 * F s / a) := by
    have hpos := hp s hs
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
    exact (hb s hs).trans_eq (by field_simp)
  refine ⟨hd, fun x y hx hxy hy ↦ ?_⟩
  have hsub := Icc_subset_Icc hx hy
  let R := fun t ↦ √(2 * F t / a)
  have hR (s : ℝ) (hs : s ∈ Icc x y) : HasDerivAt R (D s / (a * R s)) s := by
    have hpos := hp s (hsub hs)
    have hu : 0 < 2 * F s / a := by positivity
    apply ((((hF s (hsub hs)).const_mul 2).div_const a).sqrt hu.ne').congr_deriv
    dsimp only [R]
    field_simp
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := x) (b := y)
    (C := 1) (f := R) (f' := fun s ↦ D s / (a * R s))
    (fun s hs ↦ (hR s hs).hasDerivWithinAt)
  simp only [Real.norm_eq_abs, one_mul] at h
  refine h ?_ y (right_mem_Icc.mpr hxy)
  intro s hs
  have hmem := hsub (Ico_subset_Icc_self hs)
  have hpos := hp s hmem
  have hu : 0 < a * R s := by unfold R; positivity
  rw [abs_div, abs_of_pos hu, div_le_iff₀ hu, one_mul]
  exact hd s hmem

private theorem cutoff_speed_sq_bound {s t K : ℝ} (hs : s ∈ Icc 0 K) (ht : t ∈ Icc 0 K) :
    (s - t) ^ 2 ≤ K * (s + t) := by
  linarith only [mul_nonneg hs.1 ht.1, mul_le_mul_of_nonneg_left hs.2 hs.1,
    mul_le_mul_of_nonneg_left ht.2 ht.1]

private theorem transition_error_nonneg {a D R s : ℝ} (ha : 0 < a)
    (hd : -D ≤ a * (R + s)) :
    0 ≤ 2 * smoothTransition s * deriv smoothTransition s * (D + a * (R + 2 - s)) := by
  rcases le_or_gt s 1 with h | h
  · apply mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (smoothTransition.nonneg _))
      smoothTransition.monotone.deriv_nonneg)
    linarith only [hd, mul_le_mul_of_nonneg_left h ha.le]
  rw [deriv_smoothTransition_eq_zero_of_one_lt h, mul_zero, zero_mul]

private theorem transition_sq {L s : ℝ} (hL : 2 ≤ L) :
    (smoothTransition s + smoothTransition (L - s) - 1) ^ 2 =
      smoothTransition s ^ 2 + smoothTransition (L - s) ^ 2 - 1 := by
  rcases le_or_gt 1 s with h | h
  · rw [smoothTransition.one_of_one_le h]
    ring
  rw [smoothTransition.one_of_one_le (show 1 ≤ L - s by linarith only [hL, h])]
  ring

/- Write x = χ(s) and y = χ(L − s), so that w² = x² + y² − 1. The primitive
below includes w² D and the two endpoint corrections. Their derivatives
dominate the error from integration by parts. Each cutoff square goes from
zero to one, so each endpoint value occurs with coefficient one. -/
private theorem length_le_of_transition_index {D H : ℝ → ℝ} {a L m K A B : ℝ}
    (ha : 0 < a) (hm : 0 ≤ m) (hL : 2 ≤ L)
    (hK : ∀ t, deriv smoothTransition t ∈ Icc (0 : ℝ) K)
    (hD : ∀ s ∈ Icc 0 L, HasDerivAt D (H s) s) (hH : Continuous H)
    (h₀ : ∀ s ∈ Icc 0 L, -D s ≤ a * (A + s))
    (h₁ : ∀ s ∈ Icc 0 L, D s ≤ a * (B + (L - s)))
    (hindex : ∀ w : ℝ → ℝ, ContDiff ℝ ∞ w → w 0 = 0 → w L = 0 →
      0 ≤ ∫ s in (0 : ℝ)..L, m * (deriv w s) ^ 2 - (w s) ^ 2 * (a - H s)) :
    L ≤ A + B + (4 + 2 * m * K / a) := by
  let x := smoothTransition
  let y := fun s ↦ smoothTransition (L - s)
  let u := deriv smoothTransition
  let v := fun s ↦ deriv smoothTransition (L - s)
  let w := fun s ↦ x s + y s - 1
  have hx : ContDiff ℝ ∞ x := smoothTransition.contDiff (n := ⊤)
  have hy : ContDiff ℝ ∞ y := hx.comp (contDiff_const.sub contDiff_id)
  have hw : ContDiff ℝ ∞ w := (hx.add hy).sub contDiff_const
  have hx' (s : ℝ) : HasDerivAt x (u s) s := (hx.differentiable (by simp) s).hasDerivAt
  have hy' (s : ℝ) : HasDerivAt y (-v s) s := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (hx' (L - s)).comp s ((hasDerivAt_id' s).const_sub L)
  have hw' (s : ℝ) : deriv w s = u s - v s := by
    simpa only [w, Pi.add_apply, sub_eq_add_neg] using
      (((hx' s).add (hy' s)).sub_const 1).deriv
  have hχ := smoothTransition.one_of_one_le (show 1 ≤ L by linarith only [hL])
  have hi := hindex w hw (by simp [w, x, y, hχ, smoothTransition.zero])
    (by simp [w, x, y, hχ, smoothTransition.zero])
  have hInt : IntegrableOn (fun s ↦ m * (deriv w s) ^ 2 - (w s) ^ 2 * (a - H s))
      (Icc 0 L) := by
    have hwc := hw.continuous_deriv (by simp)
    have hwc' := hw.continuous
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply Continuous.continuousOn
    fun_prop
  let P := fun s ↦ m * K * (x s - y s) + a * s +
    (x s) ^ 2 * (D s + a * (A + 2 - s)) +
    (y s) ^ 2 * (D s - a * (B + 2 - (L - s))) - D s
  let Q := fun s ↦ m * K * (u s + v s) + (x s ^ 2 + y s ^ 2 - 1) * (H s - a) +
    2 * x s * u s * (D s + a * (A + 2 - s)) +
    2 * y s * v s * (-D s + a * (B + 2 - (L - s)))
  have hP (s : ℝ) (hs : s ∈ Icc 0 L) : HasDerivAt P (Q s) s := by
    have ht := hasDerivAt_id' s
    have hleft := ((hx' s).pow 2).mul
      ((hD s hs).add ((ht.const_sub (A + 2)).const_mul a))
    have hright := ((hy' s).pow 2).mul
      ((hD s hs).sub (((ht.const_sub L).const_sub (B + 2)).const_mul a))
    have hmain := (((hx' s).sub (hy' s)).const_mul (m * K)).add (ht.const_mul a)
    apply (((hmain.add hleft).add hright).sub (hD s hs)).congr_deriv
    unfold Q
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    ring
  have hcmp : 0 ≤ P L - P 0 := by
    refine hi.trans (intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
      (g' := Q) (by linarith only [hL])
      (fun s hs ↦ (hP s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hP s (Ioo_subset_Icc_self hs)).hasDerivWithinAt) hInt ?_)
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have hleft := transition_error_nonneg ha (h₀ s hs')
    have hright := transition_error_nonneg (D := -D s) ha (by
      simpa only [neg_neg] using h₁ s hs' : - -D s ≤ a * (B + (L - s)))
    have hsq : w s ^ 2 = x s ^ 2 + y s ^ 2 - 1 := transition_sq hL
    have hspeed : m * (u s - v s) ^ 2 ≤ m * (K * (u s + v s)) :=
      mul_le_mul_of_nonneg_left (cutoff_speed_sq_bound (hK s) (hK (L - s))) hm
    rw [hw', hsq]
    unfold Q
    rw [mul_assoc m K, ← neg_sub a (H s), mul_neg, sub_eq_add_neg]
    exact (add_le_add_left hspeed _).trans ((le_add_of_nonneg_right hleft).trans
      (le_add_of_nonneg_right hright))
  simp only [P, x, y, sub_zero, sub_self, smoothTransition.zero, hχ] at hcmp
  apply le_of_mul_le_mul_left _ ha
  rw [mul_add a, mul_add a 4, mul_div_cancel₀ _ ha.ne']
  linarith only [hcmp]

/-- Uniform growth of the normalized square root along the whole segment.
The constant is chosen before the length and the positive function. The
number m counts the transverse fields in the summed index inequality. -/
theorem exists_sqrt_growth_of_index_integral {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℝ} {F D H : ℝ → ℝ}, 0 ≤ L →
      (∀ s ∈ Icc 0 L, HasDerivAt F (D s) s) →
      (∀ s ∈ Icc 0 L, HasDerivAt D (H s) s) → Continuous H →
      (∀ s ∈ Icc 0 L, 0 < F s) →
      (∀ s ∈ Icc 0 L, (D s) ^ 2 ≤ 2 * a * F s) →
      (0 < L → ∀ w : ℝ → ℝ, ContDiff ℝ ∞ w → w 0 = 0 → w L = 0 →
        0 ≤ ∫ s in (0 : ℝ)..L, m * (deriv w s) ^ 2 - (w s) ^ 2 * (a - H s)) →
      ∀ t ∈ Icc 0 L, |√(2 * F t / a) - t| ≤ √(2 * F 0 / a) + C := by
  obtain ⟨K, hK, hdK⟩ := exists_deriv_smoothTransition_bound
  let C := 4 + 2 * m * K / a
  have hC : 4 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, by linarith only [hC], ?_⟩
  intro L F D H hL hF hD hH hp hb hindex
  obtain ⟨hd, hr⟩ := normalized_radius_bounds ha hF hp hb
  let R := fun t ↦ √(2 * F t / a)
  have hR₀ (t : ℝ) (ht : t ∈ Icc 0 L) : R t ≤ R 0 + t := by
    have h := (abs_le.mp (hr 0 t le_rfl ht.1 ht.2)).2
    unfold R
    linarith only [h]
  have hR₁ (t : ℝ) (ht : t ∈ Icc 0 L) : R t ≤ R L + (L - t) := by
    have h := (abs_le.mp (hr t L ht.1 ht.2 le_rfl)).1
    unfold R
    linarith only [h]
  have hlength : L ≤ R 0 + R L + C := by
    rcases le_or_gt 2 L with h | h
    · refine length_le_of_transition_index ha hm h hdK hD hH ?_ ?_
        (hindex (by linarith only [h]))
      · intro t ht
        exact ((neg_le_abs _).trans (hd t ht)).trans
          (mul_le_mul_of_nonneg_left (hR₀ t ht) ha.le)
      · intro t ht
        exact ((le_abs_self _).trans (hd t ht)).trans
          (mul_le_mul_of_nonneg_left (hR₁ t ht) ha.le)
    have hnonneg : 0 ≤ R 0 + R L := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith only [h, hC, hnonneg]
  intro t ht
  change |R t - t| ≤ R 0 + C
  apply abs_le.mpr
  constructor
  · have h : R L - R t ≤ L - t := (abs_le.mp (hr t L ht.1 ht.2 le_rfl)).2
    linarith only [h, hlength]
  · linarith only [hR₀ t ht, hC]

end LeanGeometry.Kahler
