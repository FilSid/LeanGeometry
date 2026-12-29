module

import LeanGeometry.Geometry.Kahler.FiberVariance
import Mathlib.Util.AssertNoSorry

/-! Only the centered observable needs to be orthogonal to the kernel. -/

open LeanGeometry.Kahler MeasureTheory Set
open scoped ComplexConjugate

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

variable [AddCommGroup ι] [Module ℂ ι]

example [IsFiniteMeasure μ] {S : X → ℂ} (hS : MemLp S 2 μ)
    (F : ι →ₗ[ℂ] (X → ℂ)) (hF : ∀ i, MemLp (F i) 2 μ)
    (hker : ∀ g : X → ℂ, MemLp g 2 μ →
      (∀ i, (∫ x, conj (g x) * F i x ∂μ) = 0) →
        (∫ x, conj (g x) * (S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)) ∂μ) = 0)
    {cost : ℝ} (hcost : 0 ≤ cost)
    (hbound : ∀ i, ‖∫ x, conj (S x) * F i x ∂μ‖ ^ 2 ≤ cost * ∫ x, ‖F i x‖ ^ 2 ∂μ) :
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ cost :=
  complex_variance_le_of_orthogonal hS F hF hker hcost hbound

assert_no_sorry LeanGeometry.Kahler.complex_variance_le_of_orthogonal
