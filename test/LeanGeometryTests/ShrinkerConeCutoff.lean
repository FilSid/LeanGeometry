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

-- First test with (ηχ)² v. The fixed outer cutoff η has finite energy W,
-- while the singular cutoff χ has vanishing energy B. The resulting local
-- energy bound suffices for the second test with χ times the test function.
example {K : Set X} {U D F H W η : X → ℝ} {χ B E L : ℕ → X → ℝ} {c d : ℝ}
    (hK : MeasurableSet K) (hU : ∀ᵐ x ∂μ, 0 ≤ U x) (hD : Integrable D μ)
    (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1) (hηK : ∀ x ∈ K, η x = 1)
    (hW : Integrable W μ) (hW₀ : ∀ᵐ x ∂μ, 0 ≤ W x)
    (hχ : ∀ j, Measurable (χ j)) (hχ₀ : ∀ j, ∀ᵐ x ∂μ, χ j x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ᵐ x ∂μ, Tendsto (fun j ↦ χ j x) atTop (𝓝 1))
    (hB : ∀ j, Integrable (B j) μ) (hB₀ : ∀ j, ∀ᵐ x ∂μ, 0 ≤ B j x)
    (hBlim : Tendsto (fun j ↦ ∫ x, B j x ∂μ) atTop (𝓝 0))
    (hL : ∀ j, ∀ᵐ x ∂μ, L j x ^ 2 ≤ (η x * χ j x) ^ 2 * U x * (W x + B j x))
    (hS : ∀ j, Integrable (fun x ↦ (η x * χ j x) ^ 2 * U x) μ)
    (hlocal : ∀ j, let T := fun x ↦ (η x * χ j x) ^ 2 * U x +
        (η x * χ j x) ^ 2 * D x + 2 * L j x
      Integrable T μ ∧ (∫ x, T x ∂μ) = 0)
    (hH : AEStronglyMeasurable H μ) (hF : Integrable F μ)
    (hmain : ∀ᵐ x ∂μ, ‖H x‖ ≤ F x + c * K.indicator U x)
    (hE : ∀ j, AEStronglyMeasurable (E j) μ) (hd : 0 ≤ d)
    (hbound : ∀ j, ∀ᵐ x ∂μ, E j x ^ 2 ≤ d * K.indicator U x * B j x)
    (htest : ∀ j, (∫ x, χ j x * H x + E j x ∂μ) = 0) :
    Integrable H μ ∧ (∫ x, H x ∂μ) = 0 := by
  refine integrable_and_integral_eq_zero_of_cutoff hK ?_ hU hH hF hmain hχ hχ₀ hχlim
    hB hB₀ hBlim hE hd hbound htest
  obtain ⟨C,hC⟩ := hBlim.bddAbove_range
  refine integrableOn_of_cutoff_energy (χ := fun j x ↦ η x * χ j x) (B := fun j x ↦ W x + B j x)
    (C := (∫ x, W x ∂μ) + C) hU hD ?_ ?_ (fun j ↦ hW.add (hB j)) ?_ ?_ hL hS hlocal
  · intro j
    filter_upwards [hχ₀ j] with x hx
    exact ⟨mul_nonneg (hη x).1 hx.1, (mul_le_of_le_one_right (hη x).1 hx.2).trans (hη x).2⟩
  · filter_upwards [ae_restrict_mem hK, ae_restrict_of_ae hχlim] with x hx hx'
    simpa only [hηK x hx, one_mul] using hx'
  · intro j
    filter_upwards [hW₀, hB₀ j] with x hw hb using add_nonneg hw hb
  · intro j
    rw [integral_add hW (hB j)]
    exact add_le_add le_rfl (hC (mem_range_self j))

assert_no_sorry LeanGeometry.Kahler.integrableOn_of_cutoff_energy
assert_no_sorry LeanGeometry.Kahler.integrable_and_integral_eq_zero_of_cutoff
