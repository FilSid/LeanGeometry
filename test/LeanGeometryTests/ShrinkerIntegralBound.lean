module

import LeanGeometry.Analysis.IntegralBound
import Mathlib.Util.AssertNoSorry

open LeanGeometry
open Filter MeasureTheory
open scoped Topology ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

example {f : ℕ → X → ℝ} {g u : X → ℝ} {C : ℝ}
    (hf : ∀ j, Integrable (f j) μ) (hg : Integrable g μ)
    (hle : ∀ j, g ≤ᵐ[μ] f j) (hb : ∀ j, ∫ x, f j x ∂μ ≤ C)
    (hu : ∀ᵐ x ∂μ, Tendsto (fun j ↦ f j x) atTop (𝓝 (u x))) :
    Integrable u μ ∧ ∫ x, u x ∂μ ≤ C := by
  exact integrable_of_tendsto_of_integral_le hf hg hle hb hu

assert_no_sorry LeanGeometry.integrable_of_tendsto_of_integral_le
