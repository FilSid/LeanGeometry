module

import LeanGeometry.MeasureTheory.FiberIntegralGluing
import Mathlib.Util.AssertNoSorry

open LeanGeometry MeasureTheory Set TopologicalSpace
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {Z : Y → Type*} [∀ y, MeasurableSpace (Z y)]

example [TopologicalSpace X]
    [OpensMeasurableSpace X] [LindelofSpace X] [Nonempty X]
    {μ : Measure X} {ν : Measure Y} {q : X → Y} (hq : Measurable q)
    {j : ∀ y, Z y → X} (hj : ∀ y, Measurable (j y))
    (m : ∀ y, Measure (Z y)) (ρ : ∀ y, Z y → ℝ≥0∞) (c : Y → ℝ≥0∞)
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ S ⊆ U, MeasurableSet S →
      let D := fun y ↦ c y * ∫⁻ z, (j y ⁻¹' S).indicator (ρ y) z ∂m y
      AEMeasurable D ν ∧ (μ.restrict S).map q = ν.withDensity D) :
    let D := fun y ↦ c y * ∫⁻ z, ρ y z ∂m y
    AEMeasurable D ν ∧ μ.map q = ν.withDensity D :=
  map_eq_withDensity_of_local_fiber_integral hq hj m ρ c h

assert_no_sorry LeanGeometry.map_eq_withDensity_of_local_fiber_integral
