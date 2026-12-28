module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Bounding length by a quadratic variation

For a unit-speed minimizing geodesic on a gradient shrinker, the index
form is nonnegative on parallel fields multiplied by s(L−s). The estimate
below needs only this single integral inequality and the Hamilton gradient
bound along the curve. No pointwise Ricci bound is needed here.
-/

public section
namespace LeanGeometry.Kahler

open Set MeasureTheory

private theorem sqrt_lipschitz {F D : ℝ → ℝ} {a L : ℝ} (ha : 0 < a)
    (hF : ∀ s ∈ Icc 0 L, HasDerivAt F (D s) s)
    (hp : ∀ s ∈ Icc 0 L, 0 < F s)
    (hb : ∀ s ∈ Icc 0 L, (D s) ^ 2 ≤ 2 * a * F s)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ L) :
    |√(F y) - √(F x)| ≤ √(a / 2) * (y - x) := by
  have hsub := Icc_subset_Icc hx hy
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := x) (b := y)
    (C := √(a / 2)) (f := fun s ↦ √(F s)) (f' := fun s ↦ D s / (2 * √(F s)))
    (fun s hs ↦ ((hF s (hsub hs)).sqrt (hp s (hsub hs)).ne').hasDerivWithinAt)
  simp only [Real.norm_eq_abs] at h
  refine h ?_ y (right_mem_Icc.mpr hxy)
  intro s hs
  have hmem := hsub (Ico_subset_Icc_self hs)
  have hpos := hp s hmem
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * √(F s)), div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hpos.le]
  linarith only [hb s hmem]

private theorem upper_of_sqrt {u v a t A : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a)
    (hA : v ≤ A) (h : √u - √v ≤ √(a / 2) * t) :
    u ≤ 2 * A + a * t ^ 2 := by
  have h₁ := pow_le_pow_left₀ (Real.sqrt_nonneg u) (sub_le_iff_le_add.mp h) 2
  rw [Real.sq_sqrt hu] at h₁
  have h₂ := sq_nonneg (√(a / 2) * t - √v)
  rw [sub_sq, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hv] at h₂
  rw [add_sq, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hv] at h₁
  linarith only [h₁, h₂, hA]

private theorem index_coefficient_bound {L a t A u : ℝ} (hL : 0 < L) (ha : 0 < a)
    (ht : 0 ≤ t) (ht' : t ≤ L / 2) (hA : 0 ≤ A) (hu : 0 ≤ u)
    (hb : u ≤ 2 * A + a * t ^ 2) :
    (2 * L ^ 2 - 12 * L * t + 12 * t ^ 2) * u ≤
      4 * A * L ^ 2 + 8 / 243 * a * L ^ 4 := by
  have he : 2 * L ^ 2 - 12 * L * t + 12 * t ^ 2 ≤ 2 * L ^ 2 - 6 * L * t := by
    linarith only [mul_le_mul_of_nonneg_right ht' ht]
  refine (mul_le_mul_of_nonneg_right he hu).trans ?_
  by_cases h : 0 ≤ 2 * L ^ 2 - 6 * L * t
  · refine (mul_le_mul_of_nonneg_left hb h).trans ?_
    have h₁ := mul_nonneg (sq_nonneg (9 * t - 2 * L)) (show 0 ≤ (18 * t + 2 * L) * L * a by
      positivity)
    linarith only [h₁, show 0 ≤ L * t * A by positivity]
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hu).trans (by positivity)

/-- The summed index inequality with test weight s(L−s) bounds the squared
length in terms of the endpoint values and the number of transverse fields.
F is the positive shifted potential, D its derivative and H its second derivative. -/
theorem sq_length_le_of_index_integral {F D H : ℝ → ℝ} {a L m A : ℝ}
    (hL : 0 < L) (ha : 0 < a) (hm : 0 ≤ m)
    (hF : ∀ s ∈ Icc 0 L, HasDerivAt F (D s) s)
    (hD : ∀ s ∈ Icc 0 L, HasDerivAt D (H s) s)
    (hp : ∀ s ∈ Icc 0 L, 0 < F s)
    (hb : ∀ s ∈ Icc 0 L, (D s) ^ 2 ≤ 2 * a * F s)
    (h₀ : F 0 ≤ A) (h₁ : F L ≤ A)
    (hi : IntegrableOn (fun s ↦ m * (L - 2 * s) ^ 2 -
      (s * (L - s)) ^ 2 * (a - H s)) (Icc 0 L))
    (hindex : 0 ≤ ∫ s in (0 : ℝ)..L,
      m * (L - 2 * s) ^ 2 - (s * (L - s)) ^ 2 * (a - H s)) :
    a * L ^ 2 ≤ 2430 * (m + 4 * A) := by
  let C := 4 * A * L ^ 2 + 8 / 243 * a * L ^ 4
  let P := fun s : ℝ ↦ m * L ^ 2 * s - a * (L ^ 2 * s ^ 3 / 3 - L * s ^ 4 / 2 + s ^ 5 / 5)
    + C * s + (s * (L - s)) ^ 2 * D s - 2 * (s * (L - s)) * (L - 2 * s) * F s
  let R := fun s : ℝ ↦ m * L ^ 2 - (s * (L - s)) ^ 2 * (a - H s)
    + C - (2 * L ^ 2 - 12 * L * s + 12 * s ^ 2) * F s
  have hP (s : ℝ) (hs : s ∈ Icc 0 L) : HasDerivAt P (R s) s := by
    have hx := hasDerivAt_id' s
    have hw := hx.mul (hx.const_sub L)
    have hq := (((hx.pow 3).const_mul (L^2)).div_const 3).sub
      (((hx.pow 4).const_mul L).div_const 2)
    have ht := ((hx.const_mul (m * L ^ 2)).sub
      ((hq.add ((hx.pow 5).div_const 5)).const_mul a)).add (hx.const_mul C)
    have hu := (hw.const_mul 2).mul ((hx.const_mul 2).const_sub L)
    apply ((ht.add ((hw.pow 2).mul (hD s hs))).sub (hu.mul (hF s hs))).congr_deriv
    unfold R
    simp only [Pi.mul_apply, Pi.pow_apply]
    ring
  have hA := (hp 0 (left_mem_Icc.mpr hL.le)).le.trans h₀
  have hmax (s : ℝ) (hs : s ∈ Ioo 0 L) :
      (2 * L ^ 2 - 12 * L * s + 12 * s ^ 2) * F s ≤ C := by
    have hs' : s ∈ Icc 0 L := Ioo_subset_Icc_self hs
    have hpos := (hp s hs').le
    by_cases h : s ≤ L / 2
    · have hdiff := sqrt_lipschitz ha hF hp hb le_rfl hs'.1 hs'.2
      rw [sub_zero] at hdiff
      exact index_coefficient_bound hL ha hs'.1 h hA hpos
        (upper_of_sqrt hpos (hp 0 (left_mem_Icc.mpr hL.le)).le ha h₀
          (le_trans (le_abs_self _) hdiff))
    have hdiff := sqrt_lipschitz ha hF hp hb hs'.1 hs'.2 le_rfl
    rw [abs_sub_comm] at hdiff
    rw [show 2 * L ^ 2 - 12 * L * s + 12 * s ^ 2 =
        2 * L ^ 2 - 12 * L * (L - s) + 12 * (L - s) ^ 2 by ring]
    exact index_coefficient_bound hL ha (sub_nonneg.mpr hs'.2) (by linarith) hA hpos
      (upper_of_sqrt hpos (hp L (right_mem_Icc.mpr hL.le)).le ha h₁
        (le_trans (le_abs_self _) hdiff))
  have hcmp : 0 ≤ P L - P 0 := by
    refine hindex.trans (intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
      (g' := R) hL.le (fun s hs ↦ (hP s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hP s (Ioo_subset_Icc_self hs)).hasDerivWithinAt) hi ?_)
    intro s hs
    have hh : (L - 2 * s) ^ 2 ≤ L ^ 2 := by nlinarith only [mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le)]
    unfold R
    linarith only [hmax s hs, mul_le_mul_of_nonneg_left hh hm]
  apply le_of_mul_le_mul_right _ (pow_pos hL 3)
  unfold P C at hcmp
  linarith only [hcmp]

end LeanGeometry.Kahler
