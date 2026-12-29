module

import LeanGeometry.Bridges.Kahler.FiberVarianceBochner
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Matrix Complex
open scoped Manifold ContDiff ComplexConjugate

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

example (Ω : PositiveVolume n X) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    metricMatrix (ricciVolume Ω) e z =
      -leviMatrix (fderiv ℝ (fderiv ℝ (Real.log ∘ Ω.density e)) z) :=
  ricciVolume_matrix_levi Ω e hz

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (u : FunC)
    (e : Chart n X) (z : V) :
    hw.fiberBochnerField Ω u e z =
      conj (hw.fiberLaplacian Ω u (e.val.symm z)) • hw.chartBarGradient u e z +
        barAcceleration (hw.chartBarGradient u e) z :=
  rfl

example [T2Space X] (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (u : FunC) :
    IsSmoothChartField (hw.fiberBochnerField Ω u) :=
  hw.smooth_fiberBochnerField Ω u

example [T2Space X] (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (u : FunC)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let Z := hw.chartBarGradient u e
    (star (Z z) ⬝ᵥ (metricMatrix (ricciVolume Ω) e z *ᵥ Z z)).re ≤
      ‖hw.fiberLaplacian Ω u (e.val.symm z)‖ ^ 2 +
        (fiberDivergence (Real.log ∘ Ω.density e) (hw.fiberBochnerField Ω u e) z).re :=
  hw.fiberBochner_bound Ω u e hz

assert_no_sorry LeanGeometry.Kahler.ricciVolume_matrix_levi
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fiberBochnerField
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.smooth_fiberBochnerField
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fiberBochner_bound
