module

import LeanGeometry.Geometry.Kahler.PrimitiveConstantMeasure
import Mathlib.Util.AssertNoSorry

/-! # A measure whose first derivatives vanish is a positive multiple of Haar measure -/

open LeanGeometry.Kahler
open MeasureTheory TopologicalSpace Set Filter LineDeriv
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

example {B : Opens E} (hB : IsConnected (B : Set E))
    {μ : Measure E} (hμ : ∀ᵐ x ∂μ, x ∈ B) (hne : μ ≠ 0)
    (hfin : ∀ K : Set E, K ⊆ B → IsCompact K → μ K < ⊤)
    (hd : ∀ v : E, ∀ η : 𝓓(B, ℝ), (∫ x, fderiv ℝ η x v ∂μ) = 0)
    (ν : Measure E) [ν.IsAddHaarMeasure] (hν : ν B < ⊤) :
    ∃ c : ℝ, 0 < c ∧ μ = ENNReal.ofReal c • (ν.restrict (B : Set E)) :=
  measure_eq_smul_restrict_of_derivatives hB hμ hne hfin hd ν hν

assert_no_sorry LeanGeometry.Kahler.measure_eq_smul_restrict_of_derivatives
