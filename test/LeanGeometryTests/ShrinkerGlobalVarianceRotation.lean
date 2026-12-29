module

import LeanGeometry.Bridges.Kahler.GlobalVarianceRotation
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Complex MeasureTheory Filter
open scoped Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

variable [T2Space X] [SigmaCompactSpace X]

example (hw : IsPositiveForm w) (f : FunR)
    (Ω : PositiveVolume n X) [IsLocallyFiniteMeasure (hw.measureOfVolume Ω)]
    (hi : ∀ x, let e := achart V x
      fderiv ℝ (volumeLogRatio Ω hw.volume ∘ e.val.symm) (e.val x)
        (I • hw.chartGradient f e (e.val x)) = 0)
    (t : FunR) (ht : HasCompactSupport (t : X → ℝ)) :
    (∫ x, let e := achart V x
          fderiv ℝ (t ∘ e.val.symm) (e.val x) (I • hw.chartGradient f e (e.val x))
      ∂(hw.measureOfVolume Ω)) = 0 :=
  hw.integral_rotated_gradient_eq_zero f Ω hi t ht

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_rotated_gradient_eq_zero
