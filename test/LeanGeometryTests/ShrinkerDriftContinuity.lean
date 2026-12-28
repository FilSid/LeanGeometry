module

import LeanGeometry.Geometry.Kahler.DriftContinuity
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler MeasureTheory
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯

example [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    (hw : IsPositiveForm w) (f p t : FunR) (ht : HasCompactSupport t) :
    Continuous (hw.driftLaplacian f p) ∧
    Integrable (fun x ↦ t x * hw.driftLaplacian f p x + hw.gradientPair t p x) μ :=
  ⟨hw.driftLaplacian_continuous f p, hw.integrable_drift_test f p t ht⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.driftLaplacian_continuous
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integrable_drift_test
