module

import LeanGeometry.Geometry.Kahler.PrimitiveConcavity
import Mathlib.Util.AssertNoSorry

/-! # Transfer between local volume representatives under log-concavity -/

open LeanGeometry.Kahler
open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {E : Type*} [TopologicalSpace E] [T2Space E] [SecondCountableTopology E]
  [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E]

example {B : Set E} (hB : IsOpen B)
    {μ : Measure E} [SigmaFinite μ] (hsupp : ∀ᵐ y ∂μ, y ∈ B)
    {ρ f : ℝ → E → ℝ} {g : E → ℝ}
    (hρ : ∀ s ≥ 0, AEMeasurable (ρ s) μ)
    (hf : ∀ s ≥ 0, AEMeasurable (f s) μ) (hg : AEMeasurable g μ)
    (he : ∀ s ≥ 0, μ.withDensity (fun y ↦ ENNReal.ofReal (ρ s y)) =
      μ.withDensity (fun y ↦ ENNReal.ofReal (f s y)))
    (hp : ∀ᵐ y ∂μ, 0 < g y) (hle : ∀ s ≥ 0, g ≤ᵐ[μ] f s)
    (hc : ∀ᵐ y ∂μ, ConcaveOn ℝ (Ici 0) (fun s ↦ Real.log (ρ s y)))
    (hlim : ∀ K : Set E, IsCompact K → K ⊆ B →
      Tendsto (fun s ↦ eLpNorm (f s - g) 1 (μ.restrict K)) atTop (𝓝 0))
    {s : ℝ} (hs : 0 ≤ s) :
    μ.withDensity (fun y ↦ ENNReal.ofReal (ρ s y)) =
      μ.withDensity (fun y ↦ ENNReal.ofReal (g y)) :=
  withDensity_eq_of_local_concavity hB hsupp hρ hf hg he hp hle hc hlim hs

assert_no_sorry LeanGeometry.Kahler.withDensity_eq_of_local_concavity
