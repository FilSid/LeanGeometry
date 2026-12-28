module

import LeanGeometry.Bridges.Kahler.MixedVolume
import Mathlib.Util.AssertNoSorry

/-! # Integrating a normalized power using a second metric -/

open KAWA LeanGeometry.Kahler MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w b : ↥(closedForms n X)}
local notation "J" => realEuclideanModel n
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) (hb : IsPositiveForm b) (t : X → ℝ) :
    (∫ x, t x * mixedDensity w (fun _ : Fin n ↦ b) x
      ∂(riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw))) =
    ∫ x, t x ∂(riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive b hb)) := by
  rw [hw.integral_mixedDensity_independent hb]
  simp_rw [hb.mixedDensity_self, mul_one]

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_mixedDensity_independent
