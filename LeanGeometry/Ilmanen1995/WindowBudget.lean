module

public import LeanGeometry.Ilmanen1995.GaussianClosedBallGrowth
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Explicit uniform constants for embedded regular cuts -/

namespace LeanGeometry.Ilmanen1995

open Set

noncomputable section

/-- A common upper bound for the number of pieces, including those
that do not meet the original center. -/
@[expose] public def windowCountBound (D : ℝ) : ℕ :=
  ⌈32 * gaussianBallGrowthConstant * |D| + 1⌉₊

/-- Smallness at an arbitrary input ball, independent of the point and scale. -/
@[expose] public def windowTolerance (D : ℝ) : ℝ :=
  (1 / (10^17 * ((windowCountBound D : ℝ)+1)^2))^2

/-- The same excess works on the approximating components and the limiting sheets. -/
@[expose] public def windowExcess (D ε : ℝ) : ℝ :=
  16*((windowCountBound D:ℝ)+1) * Real.sqrt ε

public theorem windowTolerance_pos (D : ℝ) : 0 < windowTolerance D := by
  unfold windowTolerance
  positivity

public theorem windowTolerance_le (D : ℝ) : windowTolerance D ≤ 1 / 10^14 := by
  have hl : 1 ≤ ((windowCountBound D : ℝ)+1)^2 := one_le_pow₀ (by simp)
  have hz : 1 / (10^17 * ((windowCountBound D : ℝ)+1)^2) ≤ 1 / 10^17 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact (pow_le_pow_left₀ (by positivity) hz 2).trans (by norm_num)

public theorem windowExcess_pos (D : ℝ) {ε : ℝ} (h : 0 < ε) : 0 < windowExcess D ε := by
  unfold windowExcess
  positivity

/-- The scale weight controls the boundary error, while the cumulative
slack over all labels is smaller than one unit of multiplicity. -/
public theorem window_budget {D ε : ℝ} (h : ε ∈ Ioc 0 (windowTolerance D)) :
    let N := (windowCountBound D : ℝ)
    let L := (Real.sqrt ε)⁻¹
    let δ := 5 * Real.pi * (N+1)/L
    let η := windowExcess D ε
    16*(N+1) ≤ L ∧ L^3 * ε^2 < Real.pi/16 ∧ δ ≤ 1 ∧
      Real.pi + δ/2 + 6*ε < Real.pi*(1+η) ∧ η ≤ 1/10^14 ∧ N * η < 1 := by
  intro N L δ η
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hp := h.1
  let w := Real.sqrt ε
  have hw : 0 < w := Real.sqrt_pos.mpr hp
  have hb : w ≤ 1 / (10^17 * (N+1)^2) :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,h.2⟩
  have hq := (le_div_iff₀ (by positivity : (0:ℝ) < 10^17 * (N+1)^2)).mp hb
  have hwN : 0 ≤ w*N := mul_nonneg hw.le hn
  have hwNN : 0 ≤ w*N^2 := mul_nonneg hw.le (sq_nonneg _)
  have hw' : w ≤ 1/10^17 := by linarith only [hq,hwN,hwNN]
  have hW : w^2 = ε := Real.sq_sqrt hp.le
  have he : ε ≤ w := by nlinarith only [hw',hw,hW]
  change 16*(N+1) ≤ w⁻¹ ∧ (w⁻¹)^3 * ε^2 < Real.pi/16 ∧
    5 * Real.pi * (N+1)/w⁻¹ ≤ 1 ∧
    Real.pi + (5*Real.pi*(N+1)/w⁻¹)/2 + 6*ε < Real.pi*(1+16*(N+1)*w) ∧
    16*(N+1)*w ≤ 1/10^14 ∧ N*(16*(N+1)*w) < 1
  rw [div_inv_eq_mul]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [← one_div,le_div_iff₀ hw]
    linarith only [hq,hwNN,hwN]
  · rw [← hW,inv_pow,inv_mul_eq_div,div_lt_iff₀ (by positivity)]
    have hh : w < Real.pi/16 := by linarith only [hw',Real.pi_gt_three]
    linarith only [mul_lt_mul_of_pos_right hh (pow_pos hw 3)]
  · have hp' := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (show 0 ≤ (N+1)*w by positivity)
    linarith only [hp',hq,hwNN,hwN]
  · linarith only [he,hw,mul_lt_mul_of_pos_right Real.pi_gt_three hw,
      mul_nonneg Real.pi_pos.le hwN]
  · linarith only [hq,hwNN,hwN]
  · linarith only [hq,hw,hwN]

end

end LeanGeometry.Ilmanen1995
