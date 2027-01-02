module

import LeanGeometry.Geometry.Submanifold.CurvatureEstimate
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenFlatDiskCounterexample

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.FlatDisk
open MeasureTheory Metric Set
open scoped ENNReal Manifold ContDiff

assert_no_sorry FlatDisk.proper
assert_no_sorry FlatDisk.smooth
assert_no_sorry FlatDisk.immersion
assert_no_sorry FlatDisk.minimal
assert_no_sorry FlatDisk.flat
assert_no_sorry FlatDisk.component
assert_no_sorry FlatDisk.genus
assert_no_sorry FlatDisk.ball_mass
assert_no_sorry FlatDisk.annular_ratio
assert_no_sorry FlatDisk.printed_iff
assert_no_sorry FlatDisk.fails_rearranged
assert_no_sorry FlatDisk.theorem3_printed_counterexample
assert_no_sorry correctedLocalCurvatureEstimate_of_smoothImmersion_Icc

-- Evaluate (10) on the same surface at the endpoint of the corrected
-- interval and at the printed counterexample. Both integrals are finite.
example :
    (∀ s ∈ Icc (1 : ℝ) 2, area (X ⁻¹' ball 0 s) = ENNReal.ofReal (Real.pi * s ^ 2)) ∧
    ENNReal.ofReal (8 * Real.pi) ≤
      ENNReal.ofReal (24 * Real.pi * 2 ^ 2 / (1 * (2 - 1) ^ 2)) ∧
    ¬ ENNReal.ofReal (8 * Real.pi) ≤
      ENNReal.ofReal (24 * Real.pi * 2 ^ 2 / (13 * (2 - 1) ^ 2)) := by
  obtain ⟨hp, h, hi, _, _, hg, hc, ha, _⟩ := theorem3_printed_counterexample
  have h₁ := correctedLocalCurvatureEstimate_of_smoothImmersion_Icc disk hp
    (h.of_le (by simp)) hi (by norm_num) zero_lt_one le_rfl
  have h₂ := fails_rearranged (by norm_num : (12 : ℝ) < 13)
  refine ⟨fun _ hs ↦ ball_mass (zero_lt_one.trans_le hs.1) hs.2, ?_, ?_⟩
  · change _ ≤ _ + _ + _ * materialImmersionAnnularAreaRatio X area 0 2 at h₁
    simpa [← show X = fun z ↦ (disk z).val from rfl, minimal, flat, hg, hc, ha] using h₁
  · simpa [minimal, flat, hg, hc, ha] using h₂

end LeanGeometryTests.IlmanenFlatDiskCounterexample
