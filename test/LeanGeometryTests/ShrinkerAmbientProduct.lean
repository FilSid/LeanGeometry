module

import LeanGeometry.Bridges.Kahler.AmbientProduct
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA MeasureTheory Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w b : ↥(closedForms n X)} [MeasurableSpace Y]
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hb : IsPositiveForm b) (hw : IsPositiveForm w)
    {j : X → Y} {F : Y → ℝ} {f : FunR} (hF : ∀ x, F (j x) = f x)
    (hf : ddC n X f = w) :
    hb.nonPluripolarTop j F = hw.nonPluripolarTop j F :=
  (hb.nonPluripolarTop_eq hw hF hf).trans (hw.nonPluripolarTop_eq hw hF hf).symm

example (hb : IsPositiveForm b) (hw : IsPositiveForm w)
    {j : X → Y} (hj : @Measurable X Y (borel X) _ j) (hr : MeasurableSet (range j))
    {F : Y → ℝ} {f : FunR} (hF : ∀ x, F (j x) = f x)
    (hf : ddC n X f = w) (ν : Measure Y) :
    letI : MeasurableSpace X := borel X
    let μ := riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)
    ν = hb.nonPluripolarTop j F ↔
      ν (range j)ᶜ = 0 ∧ ∀ s : Set Y, MeasurableSet s → s ⊆ range j → ν s = μ (j ⁻¹' s) := by
  exact hb.eq_nonPluripolarTop_iff hw hj hr hF hf ν

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.eq_nonPluripolarTop_iff
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.nonPluripolarTop
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.nonPluripolarTop_eq
