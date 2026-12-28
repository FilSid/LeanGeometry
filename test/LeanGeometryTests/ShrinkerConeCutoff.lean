module

import LeanGeometry.Geometry.Kahler.ConeCutoff
import Mathlib.Util.AssertNoSorry

/-! # Weighted integration by parts with singular cutoffs -/

open LeanGeometry.Kahler Filter MeasureTheory Set
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

-- A bounded test ψ times a gradient pairing gives the cutoff error.
example {H U ψ : X → ℝ} {χ G B : ℕ → X → ℝ} {C : ℝ}
    (hH : Integrable H μ) (hχ : ∀ j, Measurable (χ j))
    (hχ₀ : ∀ j, ∀ᵐ x ∂μ, χ j x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ᵐ x ∂μ, Tendsto (fun j ↦ χ j x) atTop (𝓝 1))
    (hU : Integrable U μ) (hU₀ : ∀ᵐ x ∂μ, 0 ≤ U x)
    (hB : ∀ j, Integrable (B j) μ) (hB₀ : ∀ j, ∀ᵐ x ∂μ, 0 ≤ B j x)
    (hBlim : Tendsto (fun j ↦ ∫ x, B j x ∂μ) atTop (𝓝 0))
    (hψ : Measurable ψ) (hψ₀ : ∀ᵐ x ∂μ, |ψ x| ≤ C) (hG : ∀ j, Measurable (G j))
    (hpair : ∀ j, ∀ᵐ x ∂μ, G j x ^ 2 ≤ U x * B j x)
    (htest : ∀ j, (∫ x, χ j x * H x + ψ x * G j x ∂μ) = 0) : (∫ x, H x ∂μ) = 0 := by
  refine integral_eq_zero_of_cutoff hH hχ hχ₀ hχlim (hU.const_mul (C ^ 2)) ?_
    hB hB₀ hBlim (fun j ↦ (hψ.mul (hG j)).aestronglyMeasurable) ?_ htest
  · exact hU₀.mono fun _ hx ↦ mul_nonneg (sq_nonneg _) hx
  · intro j
    filter_upwards [hψ₀, hpair j] with x hx hy
    change (ψ x * G j x) ^ 2 ≤ C ^ 2 * U x * B j x
    rw [mul_pow, mul_assoc]
    exact mul_le_mul (sq_le_sq.mpr (hx.trans (le_abs_self _))) hy
      (sq_nonneg _) (sq_nonneg _)

assert_no_sorry LeanGeometry.Kahler.integral_eq_zero_of_cutoff
