module

import LeanGeometry.Geometry.Kahler.FiberVarianceKernel
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler MeasureTheory Set
open scoped Manifold ContDiff ComplexConjugate

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

example (c : ℂ) (u : FunC) (x : X) : (c • u) x = c * u x :=
  complexSmoothModule_apply c u x

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [PreconnectedSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {w : ↥(closedForms n X)}

example (hw : IsPositiveForm w)
    (F : FunC → X → ℂ)
    (hibp : ∀ u : FunC, (∫ x, conj (u x) * F u x ∂μ).re = ∫ x, hw.barEnergy u x ∂μ)
    {g : X → ℂ} (hg : ∀ u, (∫ x, conj (g x) * F u x ∂μ) = 0)
    (u : FunC) (hu : g =ᵐ[μ] (u : X → ℂ)) :
    ∃ c : ℂ, ∀ᵐ x ∂μ, g x = c :=
  hw.ae_eq_const_of_barEnergy_identity F hibp hg u hu

example (hw : IsPositiveForm w)
    {S : X → ℂ} (hS : MemLp S 2 μ) (F : FunC →ₗ[ℂ] (X → ℂ))
    (hF : ∀ u, MemLp (F u) 2 μ)
    (hreg : ∀ g : X → ℂ, MemLp g 2 μ →
      (∀ u, (∫ x, conj (g x) * F u x ∂μ) = 0) → ∃ u : FunC, g =ᵐ[μ] (u : X → ℂ))
    (hibp : ∀ u : FunC, (∫ x, conj (u x) * F u x ∂μ).re = ∫ x, hw.barEnergy u x ∂μ)
    {cost : ℝ} (hcost : 0 ≤ cost)
    (hbound : ∀ u, ‖∫ x, conj (S x) * F u x ∂μ‖ ^ 2 ≤ cost * ∫ x, ‖F u x‖ ^ 2 ∂μ) :
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ cost :=
  hw.complex_fiber_variance_le_of_regular_kernel hS F hF hreg hibp hcost hbound

example (hw : IsPositiveForm w)
    {S : X → ℝ} (hS : MemLp S 2 μ) (F : FunC →ₗ[ℂ] (X → ℂ))
    (hF : ∀ u, MemLp (F u) 2 μ)
    (hreg : ∀ g : X → ℂ, MemLp g 2 μ →
      (∀ u, (∫ x, conj (g x) * F u x ∂μ) = 0) → ∃ u : FunC, g =ᵐ[μ] (u : X → ℂ))
    (hibp : ∀ u : FunC, (∫ x, conj (u x) * F u x ∂μ).re = ∫ x, hw.barEnergy u x ∂μ)
    {cost : ℝ} (hcost : 0 ≤ cost)
    (hbound : ∀ u, ‖∫ x, (S x : ℂ) * F u x ∂μ‖ ^ 2 ≤ cost * ∫ x, ‖F u x‖ ^ 2 ∂μ) :
    (∫ x, (S x - (∫ y, S y ∂μ) / μ.real univ) ^ 2 ∂μ) ≤ cost :=
  hw.fiber_variance_le_of_regular_kernel hS F hF hreg hibp hcost hbound

assert_no_sorry LeanGeometry.Kahler.complexSmoothModule
assert_no_sorry LeanGeometry.Kahler.complexSmoothModule_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ae_eq_const_of_barEnergy_identity
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fiber_variance_le_of_regular_kernel
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.complex_fiber_variance_le_of_regular_kernel
