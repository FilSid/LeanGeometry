module

public import LeanGeometry.Geometry.Kahler.RicciDensity
public import LeanGeometry.Analysis.Matrix.JacobiDet
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Variation of the logarithmic volume density

In a holomorphic chart the infinitesimal pullback of the metric consists
of the derivative of its coefficients and two terms from the differential
of the flow. After contraction these terms give the derivative of the log
determinant and twice the real part of the complex divergence. All formulas
are local, so the manifold need not be compact.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- Jacobi's formula on the open chart target. The real trace identity
also holds as an equality in ℂ. -/
theorem IsPositiveForm.log_det_fderiv (hw : IsPositiveForm w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (v : V) :
    (fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z v : ℂ) =
      ((metricMatrix w e z)⁻¹ * fderiv ℝ (metricMatrix w e) z v).trace := by
  have hr {y : V} (hy : y ∈ e.val.target) :
      ((metricMatrix w e y).det.re : ℂ) = (metricMatrix w e y).det :=
    Complex.ext (Complex.ofReal_re _) (Complex.pos_iff.mp (hw.posDef e hy).det_pos).2
  have hD : ContDiffAt ℝ ∞ (fun y ↦ (metricMatrix w e y).det.re) z :=
    Complex.reCLM.contDiff.contDiffAt.comp z (metricMatrix_det_contDiffAt w e hz)
  have hd := (hD.differentiableAt (by simp)).hasFDerivAt
  have he : (fun y ↦ (metricMatrix w e y).det) =ᶠ[𝓝 z]
      Complex.ofRealCLM ∘ (fun y ↦ (metricMatrix w e y).det.re) :=
    (e.val.open_target.eventually_mem hz).mono fun y hy ↦ (hr hy).symm
  have hc := (Complex.ofRealCLM.hasFDerivAt.comp z hd).congr_of_eventuallyEq he
  have hi := (hw.posDef e hz).det_pos.ne'
  have hj := fderiv_det_apply ((metricMatrix_smooth w e hz).differentiableAt (by simp))
    (isUnit_iff_ne_zero.mpr hi) v
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] at hj
  rw [(hd.log (hw.det_pos e hz).ne').fderiv, _root_.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_inv, hr hz, hj, inv_mul_cancel_left₀ hi]

/-- Differentiate the coefficient representation while fixing both arguments. -/
theorem fderiv_form_eval (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (p u v : V) :
    fderiv ℝ (w.val e) z p ![u,v] =
      2 * (star u ⬝ᵥ (fderiv ℝ (metricMatrix w e) z p *ᵥ v)).im := by
  let B : M →ₗ[ℝ] ℝ :=
    { toFun A := 2 * (star u ⬝ᵥ (A *ᵥ v)).im
      map_add' A C := by rw [add_mulVec, dotProduct_add, Complex.add_im, mul_add]
      map_smul' a A := by
        simp only [smul_mulVec, dotProduct_smul, Complex.smul_im, smul_eq_mul,
          RingHom.id_apply, mul_left_comm] }
  let L := B.toContinuousLinearMap
  let ev := ContinuousAlternatingMap.apply ℝ V ℝ ![u,v]
  have he : ev ∘ w.val e =ᶠ[𝓝 z] L ∘ metricMatrix w e :=
    (e.val.open_target.eventually_mem hz).mono fun y hy ↦ metricMatrix_eval w e hy u v
  have hw := ev.hasFDerivAt.comp z
    ((w.property.2.1 e z hz).1.differentiableAt (by simp)).hasFDerivAt
  have hm := L.hasFDerivAt.comp z
    ((metricMatrix_smooth w e hz).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (hw.unique (hm.congr_of_eventuallyEq he)) p

/-- The Lie derivative of a closed real (1,1) form in a holomorphic chart.
The coefficient derivative and the Jacobian terms can be separated even
when the coefficient matrix is singular. -/
theorem metricMatrix_variation (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) {U : V → V} (hU : DifferentiableAt ℂ U z)
    (b : ↥(closedForms n X))
    (h : ∀ u v, b.val e z ![u,v] = fderiv ℝ (w.val e) z (U z) ![u,v] +
      w.val e z ![fderiv ℝ U z u,v] + w.val e z ![u,fderiv ℝ U z v]) :
    let J := LinearMap.toMatrix' (fderiv ℂ U z).toLinearMap
    metricMatrix b e z = fderiv ℝ (metricMatrix w e) z (U z) +
      Jᴴ * metricMatrix w e z + metricMatrix w e z * J := by
  intro J
  have hJ (v : V) : J *ᵥ v = fderiv ℝ U z v := by
    rw [hU.fderiv_restrictScalars ℝ]
    exact LinearMap.toMatrix'_mulVec _ _
  refine metricMatrix_eq_of_eval b e fun u v ↦ ?_
  rw [h, fderiv_form_eval w e hz, metricMatrix_eval w e hz, metricMatrix_eval w e hz,
    add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_mulVec (star u) Jᴴ, ← star_mulVec, hJ, hJ, Complex.add_im, Complex.add_im,
    mul_add, mul_add]

/-- The metric trace of the Lie derivative equals the infinitesimal
change of the logarithmic volume under the holomorphic vector field.
The two occurrences of the Jacobian come from its action on the two
slots of the real form. -/
theorem IsPositiveForm.log_det_variation (hw : IsPositiveForm w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) {U : V → V} (hU : DifferentiableAt ℂ U z)
    (b : ↥(closedForms n X))
    (h : ∀ u v, b.val e z ![u,v] = fderiv ℝ (w.val e) z (U z) ![u,v] +
      w.val e z ![fderiv ℝ U z u,v] + w.val e z ![u,fderiv ℝ U z v]) :
    fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z (U z) +
      2 * (LinearMap.toMatrix' (fderiv ℂ U z).toLinearMap).trace.re =
        ((metricMatrix w e z)⁻¹ * metricMatrix b e z).trace.re := by
  let J := LinearMap.toMatrix' (fderiv ℂ U z).toLinearMap
  let A := metricMatrix w e z
  let D := fderiv ℝ (metricMatrix w e) z (U z)
  have hb : metricMatrix b e z = D + Jᴴ * A + A * J :=
    metricMatrix_variation w e hz hU b h
  have hi : IsUnit A.det := isUnit_iff_ne_zero.mpr (hw.posDef e hz).det_pos.ne'
  have ht : (A⁻¹ * metricMatrix b e z).trace = (A⁻¹ * D).trace + star J.trace + J.trace := by
    rw [hb, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add,
      Matrix.nonsing_inv_mul_cancel_left _ _ hi, ← Matrix.mul_assoc A⁻¹ Jᴴ,
      trace_mul_cycle A⁻¹ Jᴴ A, Matrix.mul_nonsing_inv A hi, Matrix.one_mul, trace_conjTranspose]
  rw [← hw.log_det_fderiv e hz (U z)] at ht
  rw [ht, Complex.add_re, Complex.add_re, Complex.star_def, Complex.conj_re,
    Complex.ofReal_re, two_mul, add_assoc]

end LeanGeometry.Kahler
