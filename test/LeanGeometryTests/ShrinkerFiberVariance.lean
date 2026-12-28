module

import LeanGeometry.Geometry.Kahler.FiberVariance
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith

/-! Apply the fiber estimate with half the integrated curvature cost,
on a finite measure space before normalizing by its mass. -/

open LeanGeometry.Kahler MeasureTheory Set
open scoped ComplexConjugate

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

example [IsFiniteMeasure μ] {S : X → ℂ} (hS : MemLp S 2 μ)
    (F : ι → X → ℂ) (hF : ∀ i, MemLp (F i) 2 μ)
    (hdense : ∀ (g : X → ℂ) (hg : MemLp g 2 μ), (∫ x, g x ∂μ) = 0 →
      hg.toLp g ∈ closure (range fun i ↦ (hF i).toLp (F i)))
    {cost : ℝ} (hcost : 0 ≤ cost)
    (hbound : ∀ i, ‖∫ x, conj (S x) * F i x ∂μ‖ ^ 2 ≤ cost * ∫ x, ‖F i x‖ ^ 2 ∂μ) :
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ cost :=
  complex_fiber_variance_le_of_dense hS F hF hdense hcost hbound

example [IsFiniteMeasure μ] {S : X → ℝ} (hS : MemLp S 2 μ)
    (F : ι → X → ℂ) (hF : ∀ i, MemLp (F i) 2 μ)
    (hdense : ∀ (g : X → ℂ) (hg : MemLp g 2 μ), (∫ x, g x ∂μ) = 0 →
      hg.toLp g ∈ closure (range fun i ↦ (hF i).toLp (F i)))
    {cost : ℝ} (hcost : 0 ≤ cost)
    (hbound : ∀ i, ‖∫ x, (S x : ℂ) * F i x ∂μ‖ ^ 2 ≤ cost * ∫ x, ‖F i x‖ ^ 2 ∂μ) :
    (∫ x, (S x - (∫ y, S y ∂μ) / μ.real univ) ^ 2 ∂μ) ≤ cost :=
  fiber_variance_le_of_dense hS F hF hdense hcost hbound

variable [AddCommGroup ι] [Module ℂ ι]

example (F : ι →ₗ[ℂ] (X → ℂ)) (hF : ∀ i, MemLp (F i) 2 μ)
    (hker : ∀ g : X → ℂ, MemLp g 2 μ →
      (∀ i, (∫ x, conj (g x) * F i x ∂μ) = 0) → ∃ c : ℂ, ∀ᵐ x ∂μ, g x = c)
    (g : X → ℂ) (hg : MemLp g 2 μ) (hg0 : (∫ x, g x ∂μ) = 0) :
    hg.toLp g ∈ closure (range fun i ↦ (hF i).toLp (F i)) :=
  mean_zero_mem_closure_of_annihilator F hF hker g hg hg0

example [IsFiniteMeasure μ] {S : X → ℂ} {R : X → ℝ} (hS : MemLp S 2 μ)
    (F : ι →ₗ[ℂ] (X → ℂ)) (hF : ∀ i, MemLp (F i) 2 μ)
    (hker : ∀ g : X → ℂ, MemLp g 2 μ →
      (∀ i, (∫ x, conj (g x) * F i x ∂μ) = 0) → ∃ c : ℂ, ∀ᵐ x ∂μ, g x = c)
    (hR : ∀ x, 0 ≤ R x)
    (hbound : ∀ i, ‖∫ x, conj (S x) * F i x ∂μ‖ ^ 2 ≤
      ((∫ x, R x ∂μ) / 2) * ∫ x, ‖F i x‖ ^ 2 ∂μ) :
    2 * (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ ∫ x, R x ∂μ := by
  have hc : 0 ≤ (∫ x, R x ∂μ) / 2 := div_nonneg (integral_nonneg hR) zero_le_two
  linarith only [complex_fiber_variance_le_of_annihilator hS F hF hker hc hbound]

example [IsFiniteMeasure μ] {S R : X → ℝ} (hS : MemLp S 2 μ)
    (F : ι →ₗ[ℂ] (X → ℂ)) (hF : ∀ i, MemLp (F i) 2 μ)
    (hker : ∀ g : X → ℂ, MemLp g 2 μ →
      (∀ i, (∫ x, conj (g x) * F i x ∂μ) = 0) → ∃ c : ℂ, ∀ᵐ x ∂μ, g x = c)
    (hR : ∀ x, 0 ≤ R x)
    (hbound : ∀ i, ‖∫ x, (S x : ℂ) * F i x ∂μ‖ ^ 2 ≤
      ((∫ x, R x ∂μ) / 2) * ∫ x, ‖F i x‖ ^ 2 ∂μ) :
    2 * (∫ x, (S x - (∫ y, S y ∂μ) / μ.real univ) ^ 2 ∂μ) ≤ ∫ x, R x ∂μ := by
  have hc : 0 ≤ (∫ x, R x ∂μ) / 2 := div_nonneg (integral_nonneg hR) zero_le_two
  linarith only [fiber_variance_le_of_annihilator hS F hF hker hc hbound]

assert_no_sorry LeanGeometry.Kahler.fiber_variance_le_of_dense
assert_no_sorry LeanGeometry.Kahler.mean_zero_mem_closure_of_annihilator
assert_no_sorry LeanGeometry.Kahler.fiber_variance_le_of_annihilator
assert_no_sorry LeanGeometry.Kahler.complex_fiber_variance_le_of_dense
assert_no_sorry LeanGeometry.Kahler.complex_fiber_variance_le_of_annihilator
