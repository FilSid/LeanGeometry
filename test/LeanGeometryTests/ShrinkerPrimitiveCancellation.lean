module

import LeanGeometry.Geometry.Kahler.PrimitiveCancellation
import Mathlib.Util.AssertNoSorry

/-! # Cancellation of the vertical and determinant measures -/

open LeanGeometry.Kahler
open MeasureTheory Set Filter
open scoped ENNReal

variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {π : X → E} {ν : Measure X} {μ : Measure E} [SigmaFinite μ]

example (hπ : Measurable π) {v : X → ℝ}
    (hv : Measurable v) (hn : ∀ x, 0 ≤ v x)
    {c : ℝ} (hc : 0 ≤ c)
    (hV : (ν.withDensity (fun x ↦ ENNReal.ofReal (v x))).map π = ENNReal.ofReal c • μ)
    {g : E → ℝ} (hg : AEMeasurable g μ)
    (h₀ : ν.map π = μ.withDensity (fun y ↦ ENNReal.ofReal (c * g y)))
    (hb : ∀ᵐ x ∂ν, v x * g (π x) ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂ν, v x * g (π x) = 1 :=
  ae_mul_eq_one_of_map_density hπ hv hn hc hV hg h₀ hb

assert_no_sorry LeanGeometry.Kahler.ae_mul_eq_one_of_map_density
