module

import LeanGeometry.Bridges.Kahler.TruncatedVolume
import Mathlib.Util.AssertNoSorry

/-! The reference metric in the determinant quotient is arbitrary.
The strict superlevels recover the entire measure even when the original
potential has no lower bound. -/

open KAWA LeanGeometry.Kahler MeasureTheory Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w b : ↥(closedForms n X)}
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hb : IsPositiveForm b) (hw : IsPositiveForm w) {f : FunR} (hf : ddC n X f = w) :
    let μ := riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)
    (∀ k : ℕ, hb.truncatedVolume f k = μ.restrict {x | -(k : ℝ) < f x}) ∧
    hb.nonPluripolarVolume f = μ ∧
    hb.nonPluripolarVolume f = hw.nonPluripolarVolume f := by
  exact ⟨hb.truncatedVolume_eq hw hf, hb.nonPluripolarVolume_eq hw hf,
    (hb.nonPluripolarVolume_eq hw hf).trans (hw.nonPluripolarVolume_eq hw hf).symm⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.truncatedVolume
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.truncatedVolume_eq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.nonPluripolarVolume
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.nonPluripolarVolume_eq
