module

import LeanGeometry.Geometry.Kahler.VolumeVariation
import LeanGeometry.Geometry.Kahler.ConeGradient
import Mathlib.Util.AssertNoSorry

/-! # Logarithmic volume variation and the Kähler gradient -/

open LeanGeometry.Kahler KAWA Matrix Filter
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

example (hw : IsPositiveForm w) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (v : V) :
    (fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z v : ℂ) =
      ((metricMatrix w e z)⁻¹ * fderiv ℝ (metricMatrix w e) z v).trace :=
  hw.log_det_fderiv e hz v

example (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) {U : V → V} (hU : DifferentiableAt ℂ U z)
    (b : ↥(closedForms n X))
    (h : ∀ u v, b.val e z ![u,v] = fderiv ℝ (w.val e) z (U z) ![u,v] +
      w.val e z ![fderiv ℝ U z u,v] + w.val e z ![u,fderiv ℝ U z v]) :
    let J := LinearMap.toMatrix' (fderiv ℂ U z).toLinearMap
    metricMatrix b e z = fderiv ℝ (metricMatrix w e) z (U z) +
      Jᴴ * metricMatrix w e z + metricMatrix w e z * J :=
  metricMatrix_variation w e hz hU b h

example (hw : IsPositiveForm w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) {U : V → V} (hU : DifferentiableAt ℂ U z)
    (b : ↥(closedForms n X))
    (h : ∀ u v, b.val e z ![u,v] = fderiv ℝ (w.val e) z (U z) ![u,v] +
      w.val e z ![fderiv ℝ U z u,v] + w.val e z ![u,fderiv ℝ U z v]) :
    fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z (U z) +
      2 * (LinearMap.toMatrix' (fderiv ℂ U z).toLinearMap).trace.re =
        ((metricMatrix w e z)⁻¹ * metricMatrix b e z).trace.re :=
  hw.log_det_variation e hz hU b h

-- Cartan's identity identifies the variation with twice the complex Hessian.
example [IsManifold 𝓘(ℂ, V) ω X] (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hU : DifferentiableAt ℂ (hw.chartGradient f e) z) :
    let U := hw.chartGradient f e
    fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z (U z) +
      2 * (LinearMap.toMatrix' (fderiv ℂ U z).toLinearMap).trace.re =
        2 * ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X f) e z).trace.re := by
  intro U
  let b := (2 : ℝ) • globalDC n X f
  have hb : b.val e =ᶠ[𝓝 z] fun y ↦ (w.val e y).curryLeft (U y) := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    rw [show U = hw.chartGradient f e from rfl, IsPositiveForm.chartGradient, map_smul,
      (hw.contraction_invertible e hy).self_apply_inverse]
    rfl
  have hd : extDeriv (b.val e) z = ((2 : ℝ) • ddC n X f).val e z := by
    rw [← exteriorDerivative_apply b e hz, show b = (2 : ℝ) • globalDC n X f from rfl,
      map_smul, exteriorDerivative_globalDC]
    rfl
  have h := chart_cartan_identity w b e hz (hU.restrictScalars ℝ) hb
  rw [hd] at h
  have hv := hw.log_det_variation e hz hU _ h
  rw [metricMatrix_smul, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul] at hv
  exact hv

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.log_det_fderiv
assert_no_sorry LeanGeometry.Kahler.metricMatrix_variation
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.log_det_variation

example (w : ↥(closedForms n X)) (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) (p u v : V) :
    fderiv ℝ (w.val e) z p ![u,v] =
      2 * (star u ⬝ᵥ (fderiv ℝ (metricMatrix w e) z p *ᵥ v)).im :=
  fderiv_form_eval w e hz p u v

assert_no_sorry LeanGeometry.Kahler.fderiv_form_eval
