module

import LeanGeometry.Bridges.Kahler.WeightedCompact
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

example (hw : IsPositiveForm w)
    (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯) : IsFiniteMeasureOnCompacts (hw.weightedVolume f) := by
  exact hw.weightedVolume_isFiniteMeasureOnCompacts f

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.weightedVolume_isFiniteMeasureOnCompacts
