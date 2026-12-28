module

import LeanGeometry.Geometry.Kahler.PrimitivePushforward
import Mathlib.Util.AssertNoSorry

/-! # Smooth test integrability and positivity for a proper pushforward -/

open LeanGeometry.Kahler
open MeasureTheory TopologicalSpace Set Filter
open scoped Distributions

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {ν : Measure X}

example [IsFiniteMeasureOnCompacts ν] {B : Opens E} {π : X → E}
    (hπ : Measurable π) (hB : ∀ x, π x ∈ B)
    (hproper : ∀ K : Set E, IsCompact K → K ⊆ B → IsCompact (π ⁻¹' K))
    {v : X → ℝ} (hv : Continuous v) (hn : ∀ x, 0 ≤ v x) :
    let μ := (ν.withDensity (fun x ↦ ENNReal.ofReal (v x))).map π
    (∀ᵐ y ∂μ, y ∈ B) ∧ (∀ K : Set E, K ⊆ B → IsCompact K → μ K < ⊤) ∧
      (∀ η : 𝓓(B, ℝ), Integrable η μ ∧
        (∫ y, η y ∂μ) = ∫ x, v x * η (π x) ∂ν) :=
  map_density_tests (ν := ν) hπ hB hproper hv hn

assert_no_sorry LeanGeometry.Kahler.map_density_tests

example [NeZero ν] {π : X → E} (hπ : Measurable π)
    {v : X → ℝ} (hv : Continuous v) (hn : ∀ x, 0 < v x) :
    (ν.withDensity (fun x ↦ ENNReal.ofReal (v x))).map π ≠ 0 :=
  map_density_ne_zero (ν := ν) hπ hv hn

assert_no_sorry LeanGeometry.Kahler.map_density_ne_zero
