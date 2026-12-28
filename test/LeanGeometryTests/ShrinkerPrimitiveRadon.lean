module

import LeanGeometry.Geometry.Kahler.PrimitiveRadon
import Mathlib.Util.AssertNoSorry

/-! # Radon–Nikodým densities for proper projections -/

open LeanGeometry.Kahler
open MeasureTheory TopologicalSpace Set Filter
open scoped ENNReal

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {ν : Measure X}

example [IsFiniteMeasureOnCompacts ν] {B : Opens E} {π : X → E}
    (hπ : Measurable π) (hB : ∀ x, π x ∈ B)
    (hproper : ∀ K : Set E, IsCompact K → K ⊆ B → IsCompact (π ⁻¹' K))
    {v : X → ℝ} (hv : Continuous v) (hn : ∀ x, 0 < v x)
    {ρ : Measure E} [SigmaFinite ρ] {c : ℝ}
    (hV : (ν.withDensity (fun x ↦ ENNReal.ofReal (v x))).map π = ENNReal.ofReal c • ρ)
    {u : X → ℝ} (hu : Continuous u) (hu₀ : ∀ x, 0 ≤ u x) :
    ∃ f : E → ℝ, Measurable f ∧ (∀ y, 0 ≤ f y) ∧ LocallyIntegrableOn f B ρ ∧
      (ν.withDensity (fun x ↦ ENNReal.ofReal (u x))).map π =
        ρ.withDensity (fun y ↦ ENNReal.ofReal (f y)) :=
  exists_map_density hπ hB hproper hv hn hV hu hu₀

assert_no_sorry LeanGeometry.Kahler.exists_map_density
