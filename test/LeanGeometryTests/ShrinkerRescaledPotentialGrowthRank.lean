module

import LeanGeometry.Analysis.RescaledPotentialGrowthRank
import Mathlib.Util.AssertNoSorry

open Filter LeanGeometry Set Topology MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

example {D : ℝ → X → ℝ} {w : X → ℝ} {n : ℕ}
    (hμ : μ ≠ 0) (hw : Integrable w μ)
    (hD : ∀ u ∈ Ioc (0 : ℝ) 1, Integrable (D u) μ)
    (hr : ∀ x, ∃ r : ℕ, r ≤ n ∧ ∃ c : ℝ, 0 < c ∧
      (∀ u ∈ Ioc (0 : ℝ) 1, u ^ r * D u x / u ^ n ∈ Icc 0 (w x)) ∧
      Tendsto (fun u : ℝ ↦ u ^ r * D u x / u ^ n) (𝓝[>] 0) (𝓝 c)) :
    ∃ d : ℕ, d ≤ n ∧ ∃ L : ℝ, 0 < L ∧
      Tendsto (fun u : ℝ ↦ u ^ d * (∫ x, D u x ∂μ) / u ^ n) (𝓝[>] 0) (𝓝 L) ∧
      ((∫ x, w x ∂μ) ≤ L → ∀ᵐ x ∂μ,
        Tendsto (fun u : ℝ ↦ u ^ d * D u x / u ^ n) (𝓝[>] 0) (𝓝 (w x))) :=
  exists_normalized_density_limit hμ hw hD hr

assert_no_sorry LeanGeometry.exists_normalized_density_limit
