module

import LeanGeometry.Bridges.Kahler.FiberVarianceIBP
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

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (u : FunC) :
    IsSmoothChartField (hw.chartBarGradient u) ∧
      ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (hw.fiberLaplacian Ω u) ∧
      MemLp (hw.fiberLaplacian Ω u) 2 (hw.measureOfVolume Ω) ∧
      (∫ x, hw.fiberLaplacian Ω u x ∂(hw.measureOfVolume Ω)) = 0 :=
  ⟨hw.isSmoothChartField_barGradient u, hw.smooth_fiberLaplacian Ω u,
    hw.memLp_fiberLaplacian Ω u, hw.integral_fiberLaplacian Ω u⟩

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (t u : FunC) :
    (∫ x, conj (t x) * hw.fiberLaplacian Ω u x ∂(hw.measureOfVolume Ω)) =
    ∫ x, let e := achart V x
         star (barCoeffs (t ∘ e.val.symm) (e.val x)) ⬝ᵥ hw.chartBarGradient u e (e.val x)
      ∂(hw.measureOfVolume Ω) :=
  hw.integral_fiberLaplacian_mul Ω t u

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (u : FunC) :
    (∫ x, conj (u x) * hw.fiberLaplacian Ω u x ∂(hw.measureOfVolume Ω)).re =
      ∫ x, hw.barEnergy u x ∂(hw.measureOfVolume Ω) :=
  hw.integral_fiberLaplacian_self Ω u

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.isSmoothChartField_barGradient
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.smooth_fiberLaplacian
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.memLp_fiberLaplacian
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_fiberLaplacian
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_fiberLaplacian_mul
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_fiberLaplacian_self
