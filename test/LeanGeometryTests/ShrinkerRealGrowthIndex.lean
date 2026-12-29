module

import LeanGeometry.Bridges.Kahler.ShrinkerRealGrowthIndex
import Mathlib.Util.AssertNoSorry

open Set LeanGeometry.Kahler
open scoped ContDiff

example {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℝ} {F D H : ℝ → ℝ}, 0 ≤ L →
      (∀ s ∈ Icc 0 L, HasDerivAt F (D s) s) →
      (∀ s ∈ Icc 0 L, HasDerivAt D (H s) s) → Continuous H →
      (∀ s ∈ Icc 0 L, 0 < F s) →
      (∀ s ∈ Icc 0 L, (D s) ^ 2 ≤ 2 * a * F s) →
      (0 < L → ∀ w : ℝ → ℝ, ContDiff ℝ ∞ w → w 0 = 0 → w L = 0 →
        0 ≤ ∫ s in (0 : ℝ)..L, m * (deriv w s) ^ 2 - (w s) ^ 2 * (a - H s)) →
      ∀ t ∈ Icc 0 L, |√(2 * F t / a) - t| ≤ √(2 * F 0 / a) + C :=
  exists_sqrt_growth_of_index_integral ha hm

assert_no_sorry LeanGeometry.Kahler.exists_sqrt_growth_of_index_integral
