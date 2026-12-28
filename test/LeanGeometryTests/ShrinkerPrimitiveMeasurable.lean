module

import LeanGeometry.Geometry.Kahler.PrimitiveMeasurable
import Mathlib.Util.AssertNoSorry

/-! # Measurability of the weak base determinant -/

open LeanGeometry.Kahler
open KAWA Matrix Complex MeasureTheory Set

variable {d : ℕ} {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] {μ : Measure E}
local notation "V" => (Fin d → ℂ)
local notation "M" => Matrix (Fin d) (Fin d) ℂ

example {B : Set E} (hB : MeasurableSet B)
    {β : E → M} (hβ : ∀ x ∈ B, (β x).IsHermitian)
    (hL : ∀ v : V, LocallyIntegrableOn (fun x ↦ 2 * (star v ⬝ᵥ (β x *ᵥ v)).re) B μ) :
    AEMeasurable (fun x ↦ (β x).det.re) (μ.restrict B) :=
  aemeasurable_det_of_lines hB hβ hL

assert_no_sorry LeanGeometry.Kahler.aemeasurable_det_of_lines
