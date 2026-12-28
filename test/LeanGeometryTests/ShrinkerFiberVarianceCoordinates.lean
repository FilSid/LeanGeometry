module

import LeanGeometry.Geometry.Kahler.FiberVarianceCoordinates
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Matrix
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (u : FunC) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    hw.fiberLaplacian Ω u (e.val.symm z) =
      -(((metricMatrix w e z)⁻¹ * complexLeviMatrix (u ∘ e.val.symm) z).trace +
        holomorphicPart (fderiv ℝ (volumeLogRatio Ω hw.volume ∘ e.val.symm) z)
          (hw.chartBarGradient u e z)) := by
  rw [hw.fiberLaplacian_apply Ω u e hz, hw.fiberDivergence_barGradient Ω u e hz]

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fiberDivergence_barGradient
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fiberLaplacian_apply
