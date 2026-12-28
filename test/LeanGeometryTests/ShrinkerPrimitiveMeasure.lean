module

import LeanGeometry.Geometry.Kahler.PrimitiveMeasure
import Mathlib.Util.AssertNoSorry

/-! # Identification by smooth compact tests on an open set -/

open LeanGeometry.Kahler
open MeasureTheory TopologicalSpace Set Filter
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

example {B : Opens E} {μ ν : Measure E} [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ B) (hν : ∀ᵐ x ∂ν, x ∈ B)
    (hi : ∀ η : 𝓓(B, ℝ), Integrable η μ)
    (he : ∀ η : 𝓓(B, ℝ), (∫ x, η x ∂μ) = ∫ x, η x ∂ν) : μ = ν :=
  measure_eq_of_integral_test hμ hν hi he

assert_no_sorry LeanGeometry.Kahler.measure_eq_of_integral_test
