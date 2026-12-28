module

import LeanGeometry.Bridges.Kahler.TestLocality
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open MeasureTheory Set TopologicalSpace Topology
open scoped Distributions

variable {X Y E : Type*} [MeasurableSpace X] [TopologicalSpace Y] [Nonempty Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Test" => 𝓓((⊤ : Opens E), ℝ)

example (μ : Measure X) {p : Y → E} (hp : IsClosedEmbedding p)
    (T : Test →+ ℂ) (D : Test →+ (X → ℂ))
    (h : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      ∀ φ : Test, tsupport (φ ∘ p) ⊆ U → Integrable (D φ) μ ∧ T φ = ∫ x, D φ x ∂μ)
    (φ : Test) : Integrable (D φ) μ ∧ T φ = ∫ x, D φ x ∂μ := by
  exact integral_eq_of_local_tests μ hp T D h φ

assert_no_sorry LeanGeometry.Kahler.integral_eq_of_local_tests
