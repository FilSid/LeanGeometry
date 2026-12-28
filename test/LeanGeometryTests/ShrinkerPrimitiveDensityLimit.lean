module

import LeanGeometry.Geometry.Kahler.PrimitiveDensityLimit
import Mathlib.Util.AssertNoSorry

/-! # Existence and local L¹ convergence for normalized pushforward densities -/

open LeanGeometry.Kahler
open MeasureTheory TopologicalSpace Set Filter
open scoped ENNReal Topology

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {ν : Measure X}

example [IsFiniteMeasureOnCompacts ν]
    {B : Opens E} {π : X → E} (hπ : Measurable π) (hB : ∀ x, π x ∈ B)
    (hproper : ∀ K : Set E, IsCompact K → K ⊆ B → IsCompact (π ⁻¹' K))
    {μ : Measure E} [SigmaFinite μ] {ι : Type*} {l : Filter ι}
    {v u m : ι → X → ℝ} {g : E → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hv : ∀ j, Continuous (v j)) (hn : ∀ j x, 0 < v j x)
    (hu : ∀ j, Continuous (u j)) (hu₀ : ∀ j x, 0 ≤ u j x)
    (hg : AEMeasurable g μ) (hg₀ : ∀ᵐ y ∂μ, 0 ≤ g y)
    (hV : ∀ j, (ν.withDensity (fun x ↦ ENNReal.ofReal (v j x))).map π = ENNReal.ofReal c • μ)
    (hbound : ∀ K : Set E, IsCompact K → K ⊆ B →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ j, ∀ᵐ x ∂ν, π x ∈ K →
        0 ≤ u j x - v j x * g (π x) ∧ u j x - v j x * g (π x) ≤ L * m j x)
    (hmass : ∀ K : Set E, IsCompact K → K ⊆ B →
      Tendsto (fun j ↦ ∫⁻ x in π ⁻¹' K, ENNReal.ofReal (m j x) ∂ν) l (𝓝 0)) :
    ∃ f : ι → E → ℝ,
      (∀ j, Measurable (f j) ∧ (∀ y, 0 ≤ f j y) ∧ LocallyIntegrableOn (f j) B μ ∧
        (ν.withDensity (fun x ↦ ENNReal.ofReal (u j x))).map π =
          μ.withDensity (fun y ↦ ENNReal.ofReal (f j y))) ∧
      (∀ j, ∀ᵐ y ∂μ, c * g y ≤ f j y) ∧
      ∀ K : Set E, IsCompact K → K ⊆ B →
        Tendsto (fun j ↦ eLpNorm (f j - (fun y ↦ c * g y)) 1 (μ.restrict K)) l (𝓝 0) :=
  exists_density_limit_of_vertical_error hπ hB hproper hc hv hn hu hu₀ hg hg₀ hV hbound hmass

assert_no_sorry LeanGeometry.Kahler.exists_density_limit_of_vertical_error
