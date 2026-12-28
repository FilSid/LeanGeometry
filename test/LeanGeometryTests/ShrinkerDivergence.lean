module

import LeanGeometry.Geometry.Kahler.GradientDivergence
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (t p : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    let U := fun y ↦ t (e.val.symm y) • hw.chartGradient p e y
    LinearMap.trace ℝ V (fderiv ℝ U z).toLinearMap +
        fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z (U z) =
      t (e.val.symm z) * (2 * ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z).trace.re) +
        hw.gradientPair t p (e.val.symm z) :=
  hw.scaledGradient_divergence t p e hz

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.scaledGradient_divergence
