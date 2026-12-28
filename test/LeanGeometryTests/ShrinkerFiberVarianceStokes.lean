module

import LeanGeometry.Bridges.Kahler.FiberVarianceStokes
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler MeasureTheory
open scoped Manifold ContDiff ComplexConjugate

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

variable [T2Space X] [CompactSpace X]

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X) :
    IsFiniteMeasure (hw.measureOfVolume Ω) ∧ (hw.measureOfVolume Ω).IsOpenPosMeasure :=
  ⟨hw.measureOfVolume_finite Ω, hw.measureOfVolume_isOpenPosMeasure Ω⟩

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X) {Z : Chart n X → V → V}
    (hZ : IsSmoothChartField Z) :
    (∫ x, let e := achart V x
          (fiberDivergence (Real.log ∘ Ω.density e) (Z e) (e.val x)).re
      ∂(hw.measureOfVolume Ω)) = 0 :=
  hw.integral_fiberDivergence_re Ω hZ

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.measureOfVolume_finite
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.measureOfVolume_isOpenPosMeasure
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_fiberDivergence_re

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X) {Z : Chart n X → V → V}
    (hZ : IsSmoothChartField Z) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (fiberDivergenceOn Ω Z) ∧
    (∫ x, fiberDivergenceOn Ω Z x ∂(hw.measureOfVolume Ω)) = 0 :=
  ⟨hw.smooth_fiberDivergence Ω hZ, hw.integral_fiberDivergence Ω hZ⟩

assert_no_sorry LeanGeometry.Kahler.fiberDivergenceOn
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.smooth_fiberDivergence
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_fiberDivergence
