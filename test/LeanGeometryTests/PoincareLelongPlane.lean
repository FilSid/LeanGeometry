module

import LeanGeometry.Analysis.PoincareLelongPlane
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Ring

/-! Normal-coordinate logarithms, including the multiplicity of a branch point. -/

open LeanGeometry InnerProductSpace Laplacian MeasureTheory
open scoped ContDiff

example (φ : ℂ → ℝ) (z : ℂ) :
    Δ φ z = fderiv ℝ (fderiv ℝ φ) z 1 1 + fderiv ℝ (fderiv ℝ φ) z Complex.I Complex.I :=
  laplacian_complex_plane_apply φ z

example : LocallyIntegrable (fun z : ℂ ↦ Real.log (Complex.normSq z)) volume :=
  locallyIntegrable_log_normSq

variable {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)

include hφ hc

example (a : ℂ) :
    Integrable (fun z ↦ Real.log (Complex.normSq (z - a)) * ((1 / 2 : ℝ) * Δ φ z)) volume :=
  integrable_log_normSq_sub_mul_laplacian (hφ.of_le (by simp)) hc a

example (a : ℂ) :
    (∫ z : ℂ, Real.log (Complex.normSq (z - a)) * ((1 / 2 : ℝ) * Δ φ z)) =
      2 * Real.pi * φ a :=
  integral_log_normSq_sub_mul_laplacian (hφ.of_le (by simp)) hc a

example :
    Integrable (fun z ↦ Real.log (Complex.normSq z) * ((1 / 2 : ℝ) * Δ φ z)) volume :=
  integrable_log_normSq_mul_laplacian (hφ.of_le (by simp)) hc

example :
    (∫ z : ℂ, Real.log (Complex.normSq z) * ((1 / 2 : ℝ) * Δ φ z)) = 2 * Real.pi * φ 0 :=
  integral_log_normSq_mul_laplacian (hφ.of_le (by simp)) hc

-- A branch of order d gives multiplicity d for the pullback of the simple zero.
-- Any finite value at the pole gives the same pairing.
example (a : ℂ) (d : ℕ) (g : ℂ → ℝ)
    (hg : ∀ z ≠ a, g z = Real.log (Complex.normSq ((z - a) ^ d))) :
    (∫ z : ℂ, g z * ((1 / 2 : ℝ) * Δ φ z)) = 2 * Real.pi * (d : ℝ) * φ a := by
  calc
    _ = ∫ z : ℂ, (d : ℝ) * (Real.log (Complex.normSq (z - a)) * ((1 / 2 : ℝ) * Δ φ z)) := by
      apply integral_congr_ae
      filter_upwards [Measure.ae_ne volume a] with z hz
      rw [hg z hz, map_pow, Real.log_pow, mul_assoc]
    _ = _ := by
      rw [integral_const_mul, integral_log_normSq_sub_mul_laplacian (hφ.of_le (by simp)) hc]
      ring

assert_no_sorry LeanGeometry.laplacian_complex_plane_apply
assert_no_sorry LeanGeometry.locallyIntegrable_log_normSq
assert_no_sorry LeanGeometry.integrable_log_normSq_sub_mul_laplacian
assert_no_sorry LeanGeometry.integral_log_normSq_sub_mul_laplacian
assert_no_sorry LeanGeometry.integrable_log_normSq_mul_laplacian
assert_no_sorry LeanGeometry.integral_log_normSq_mul_laplacian
