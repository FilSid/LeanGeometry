module

import LeanGeometry.Geometry.Kahler.ConeTestBounds
import LeanGeometry.Geometry.Kahler.ConeEnergy
import Mathlib.Util.AssertNoSorry

/-! # Energy rigidity from tests with cutoffs on each sublevel -/

open LeanGeometry.Kahler Filter MeasureTheory Set
open scoped Topology

-- The cutoff sequence is allowed to vary with the sublevel. No global
-- energy bound is imposed on the difference of the potentials.
example {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [NeZero μ]
    {f u G U : X → ℝ} {d : ℝ}
    (hf : Measurable f) (hu : Measurable u) (hf₀ : ∀ x, 0 ≤ f x) (hu₀ : ∀ x, -f x ≤ u x)
    (hu₁ : ∀ b : ℝ, ∃ C, ∀ x, f x ≤ b → |u x| ≤ C)
    (hG : Integrable G μ) (hG₀ : ∀ x, 0 ≤ G x) (hc : Continuous U) (hU₀ : ∀ x, 0 ≤ U x)
    (hU : ∀ b, IntegrableOn U {x | f x ≤ b} μ)
    (hlocal : ∀ b : ℝ, ∃ χ B A : ℕ → X → ℝ,
      (∀ j, Measurable (χ j)) ∧ (∀ j, ∀ᵐ x ∂μ, χ j x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᵐ x ∂μ, Tendsto (fun j ↦ χ j x) atTop (𝓝 1)) ∧
      (∀ j, Integrable (B j) μ) ∧ (∀ j, ∀ᵐ x ∂μ, 0 ≤ B j x) ∧
      Tendsto (fun j ↦ ∫ x, B j x ∂μ) atTop (𝓝 0) ∧
      (∀ j, Measurable (A j)) ∧ (∀ j, ∀ᵐ x ∂μ, A j x ^ 2 ≤ U x * B j x) ∧
      ∀ η ψ : ℝ → ℝ, ContDiff ℝ 1 η → ContDiff ℝ 1 ψ →
      (∀ t, b ≤ t → η t = 0) → ∀ j,
        let H := fun x ↦ η (f x) * ψ (u x) * d +
          deriv η (f x) * ψ (u x) * (2 * f x - G x) + η (f x) * deriv ψ (u x) * U x
        (∫ x, χ j x * H x + η (f x) * ψ (u x) * A j x ∂μ) = 0) :
    d = 0 ∧ ∀ x, U x = 0 := by
  apply drift_and_energy_eq_zero_of_product_tests hf₀ hu₀ hG₀ hG hc hU₀
  rintro η ψ hη hψ ⟨b,hb⟩
  obtain ⟨χ,B,A,hχ,hχ₀,hχlim,hB,hB₀,hBlim,hA,hpair,htest⟩ := hlocal b
  have h := product_test_of_cutoffs (c := 0) (d := d) hf hu ⟨0,hf₀⟩ hu₁ hG hU
    (Eventually.of_forall hU₀) η ψ hη hψ hb hχ hχ₀ hχlim hB hB₀ hBlim hA hpair
    (by simpa only [zero_add] using htest η ψ hη hψ hb)
  simpa only [zero_add] using h

assert_no_sorry LeanGeometry.Kahler.product_test_of_cutoffs
