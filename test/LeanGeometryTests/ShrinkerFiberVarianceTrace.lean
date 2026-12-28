module

import LeanGeometry.Geometry.Kahler.FiberVarianceTrace
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Matrix Filter
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

example {A : V → Matrix (Fin n) (Fin n) ℂ} {Z : V → V} {z : V}
    (hA : DifferentiableAt ℝ A z) (hZ : DifferentiableAt ℝ Z z) (v : V) :
    fderiv ℝ (fun y ↦ A y *ᵥ Z y) z v =
      fderiv ℝ A z v *ᵥ Z z + A z *ᵥ fderiv ℝ Z z v :=
  fderiv_matrix_mulVec_apply hA hZ v

example (hw : IsPositiveForm w) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    {Z b : V → V} (hZ : DifferentiableAt ℝ Z z)
    (hb : b =ᶠ[𝓝 z] fun y ↦ metricMatrix w e y *ᵥ Z y) :
    fiberDivergence (fun y ↦ Real.log (metricMatrix w e y).det.re) Z z =
      ∑ i, ((metricMatrix w e z)⁻¹ *ᵥ wirtinger b z (Pi.single i 1)) i :=
  hw.fiberDivergence_metric e hz hZ hb

assert_no_sorry LeanGeometry.Kahler.fderiv_matrix_mulVec_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fiberDivergence_metric
