module

import LeanGeometry.Geometry.Kahler.FiberVarianceOperator
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Matrix
open scoped Manifold ContDiff ComplexConjugate

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (u v : FunC) (c : ℂ) :
    hw.fiberLaplacian Ω (c • u + v) =
      c • hw.fiberLaplacian Ω u + hw.fiberLaplacian Ω v := by
  rw [map_add, map_smul]

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (u : FunC) (x : X) :
    let e := achart V x
    let Z (y : V) := star (u (e.val.symm y)) • hw.chartBarGradient u e y
    (fiberDivergence (Real.log ∘ Ω.density e) Z (e.val x)).re =
      hw.barEnergy u x - (conj (u x) * hw.fiberLaplacian Ω u x).re :=
  hw.fiberLaplacian_product Ω u x

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fiberLaplacian
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fiberLaplacian_product
