module

public import LeanGeometry.GMT.QValued.Matching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Constant-speed factors in a squared-distance splitting

Metric step toward the interval case of De Lellis–Spadaro,
*Q-valued functions revisited*, arXiv:0803.0060v4, Proposition 3.6.
Equality in the product distance along the path forces the speed of
each component to be constant, including when a component is stationary.
-/

public section
namespace LeanGeometry.QValued
open Set

private theorem factor_of_sq {F G H : Type*} [PseudoMetricSpace F] [PseudoMetricSpace G]
    [PseudoMetricSpace H] {a b : ℝ} (hab : a < b) (f : ℝ → F) (g : ℝ → G) (h : ℝ → H)
    (hf : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (f x) (f y) = dist (f a) (f b) / (b-a) * |x-y|)
    (hs : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      dist (f x) (f y) ^ 2 = dist (g x) (g y) ^ 2 + dist (h x) (h y) ^ 2) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (g x) (g y) = dist (g a) (g b) / (b-a) * |x-y| := by
  let U := dist (g a) (g b) / (b-a)
  let V := dist (h a) (h b) / (b-a)
  let P (x y : ℝ) := U * dist (g x) (g y) + V * dist (h x) (h y)
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  have hlen := sub_pos.mpr hab
  have hU : 0 ≤ U := div_nonneg dist_nonneg hlen.le
  have hV : 0 ≤ V := div_nonneg dist_nonneg hlen.le
  have hscale : (dist (f a) (f b) / (b-a)) ^ 2 = U ^ 2 + V ^ 2 := by
    simp only [U, V, div_pow, hs a ha b hb, add_div]
  -- This identity measures the defect in the component speeds on each segment.
  have defect (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc a b) :
      (dist (g x) (g y) - U * |x-y|) ^ 2 + (dist (h x) (h y) - V * |x-y|) ^ 2 =
        2 * |x-y| * ((U ^ 2 + V ^ 2) * |x-y| - P x y) := by
    have hid := (hs x hx y hy).symm
    rw [hf x hx y hy, mul_pow, hscale] at hid
    dsimp only [P]
    linear_combination hid
  have hP (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc a b) :
      P x y ≤ (U ^ 2 + V ^ 2) * |x-y| := by
    by_cases he : x = y
    · simp [he, P]
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (mul_pos zero_lt_two (abs_pos.mpr (sub_ne_zero.mpr he)))
    rw [← defect x hx y hy]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, abs_sub_comm]
    exact this y hy x hx (le_of_not_ge hxy)
  -- Summing over [a,x], [x,y], [y,b] forces equality on each segment.
  have hsum : (U ^ 2 + V ^ 2) * (b-a) ≤ P a x + P x y + P y b := by
    have hg : U * (b-a) ≤ dist (g a) (g x) + dist (g x) (g y) + dist (g y) (g b) := by
      rw [show U * (b-a) = dist (g a) (g b) from div_mul_cancel₀ _ hlen.ne']
      exact dist_triangle4 _ _ _ _
    have hh : V * (b-a) ≤ dist (h a) (h x) + dist (h x) (h y) + dist (h y) (h b) := by
      rw [show V * (b-a) = dist (h a) (h b) from div_mul_cancel₀ _ hlen.ne']
      exact dist_triangle4 _ _ _ _
    dsimp only [P]
    linarith only [mul_le_mul_of_nonneg_left hg hU, mul_le_mul_of_nonneg_left hh hV]
  have hax := hP a ha x hx
  have hyb := hP y hy b hb
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hax
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.2)] at hyb
  have heq : P x y = (U ^ 2 + V ^ 2) * |x-y| := by
    refine le_antisymm (hP x hx y hy) ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith only [hax, hyb, hsum]
  have hzero := defect x hx y hy
  rw [heq, sub_self, mul_zero] at hzero
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  exact le_antisymm (by linarith only [hzero, sq_nonneg (dist (h x) (h y) - V * |x-y|)])
    (sq_nonneg _)

attribute [local instance] matchingMetric

/-- A matching geodesic split by a Pythagorean identity has geodesic
components, with their own endpoint speeds. Exchanging the factors
gives the same statement for the second component. -/
theorem dls_geodesic_factor {E : Type*} [NormedAddCommGroup E] {Q K L : ℕ} {a b : ℝ}
    (hab : a < b) (f : ℝ → Sym E Q) (g : ℝ → Sym E K) (h : ℝ → Sym E L)
    (hf : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      matchingDist (f x) (f y) = matchingDist (f a) (f b) / (b-a) * |x-y|)
    (hs : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, matchingDist (f x) (f y) ^ 2 =
      matchingDist (g x) (g y) ^ 2 + matchingDist (h x) (h y) ^ 2) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      matchingDist (g x) (g y) = matchingDist (g a) (g b) / (b-a) * |x-y| :=
  factor_of_sq hab f g h hf hs

end LeanGeometry.QValued
