module

import LeanGeometry.Geometry.Kahler.DriftBochnerBarrierPower
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open Real Filter
open scoped ContDiff Topology

example {a rate : ℝ} (ha : 0 < a) (hrate : a < rate) (κ : ℝ) :
    ∃ (g : ℝ → ℝ) (R : ℝ), ContDiff ℝ ∞ g ∧ (∀ t, 0 < g t) ∧
      (∀ t, 1 ≤ t → g t ^ 2 ≤ t ^ (rate / a - 1)) ∧
      ∀ t v, R < t → 0 ≤ v → v ≤ 2 * a * t →
        deriv g t * (κ - 2 * a * t) + deriv (deriv g) t * v < (a - rate) * g t :=
  exists_smooth_power_barrier ha hrate κ

assert_no_sorry LeanGeometry.Kahler.exists_smooth_power_barrier
