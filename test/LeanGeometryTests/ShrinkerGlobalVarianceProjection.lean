module

import LeanGeometry.Geometry.Kahler.GlobalVarianceProjection
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Set MeasureTheory
open scoped ComplexConjugate

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

example [IsFiniteMeasure μ]
    (F : ι → X → ℂ) (hF : ∀ i, MemLp (F i) 2 μ)
    (h₀ : ∀ i, (∫ x, F i x ∂μ) = 0)
    {S : X → ℂ} (hS : MemLp S 2 μ)
    (hc : ∀ p : X → ℂ, MemLp p 2 μ → (∀ i, (∫ x, conj (p x) * F i x ∂μ) = 0) →
      (∀ q : X → ℂ, MemLp q 2 μ → (∀ i, (∫ x, conj (q x) * F i x ∂μ) = 0) →
        (∫ x, ‖q x - S x‖ ^ 2 ∂μ) ≤ (∫ x, ‖p x - S x‖ ^ 2 ∂μ) → q =ᵐ[μ] p) →
      ∃ c : ℂ, ∀ᵐ x ∂μ, p x = c)
    (u : X → ℂ) (hu : MemLp u 2 μ) (ht : ∀ i, (∫ x, conj (u x) * F i x ∂μ) = 0) :
    (∫ x, conj (u x) * (S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)) ∂μ) = 0 :=
  integral_centered_eq_zero_of_nearest_constant F hF h₀ hS hc u hu ht

assert_no_sorry LeanGeometry.Kahler.integral_centered_eq_zero_of_nearest_constant
