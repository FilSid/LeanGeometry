module

public import LeanGeometry.Geometry.Kahler.FiberVarianceOperator
import LeanGeometry.Geometry.Kahler.ChernSymmetry
import LeanGeometry.Geometry.Kahler.VolumeVariation

/-! # The trace formula for weighted holomorphic divergence

The first derivatives of the metric contract to the logarithmic
derivative of its determinant by Kähler symmetry. The leftover drift
is therefore the derivative of the logarithm of the volume ratio.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter
open scoped ContDiff Manifold Matrix.Norms.Elementwise ComplexOrder Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- Product rule for a matrix and a column with the elementwise norm. -/
theorem fderiv_matrix_mulVec_apply {A : V → M} {Z : V → V} {z : V}
    (hA : DifferentiableAt ℝ A z) (hZ : DifferentiableAt ℝ Z z) (v : V) :
    fderiv ℝ (fun y ↦ A y *ᵥ Z y) z v =
      fderiv ℝ A z v *ᵥ Z z + A z *ᵥ fderiv ℝ Z z v := by
  have hd : DifferentiableAt ℝ (fun y ↦ A y *ᵥ Z y) z := by
    refine differentiableAt_pi.mpr fun i ↦ ?_
    simp only [mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun k _ ↦
      (differentiableAt_matrix_entry hA i k).mul (differentiableAt_pi.mp hZ k)
  funext i
  have h : fderiv ℝ (fun y ↦ (A y *ᵥ Z y) i) z v =
      fderiv ℝ (fun y ↦ A y *ᵥ Z y) z v i := by rw [fderiv_apply hd]; rfl
  rw [← h]
  simp only [Pi.add_apply, mulVec, dotProduct]
  rw [fderiv_fun_sum, _root_.sum_apply, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fderiv_fun_mul (differentiableAt_matrix_entry hA i k) (differentiableAt_pi.mp hZ k)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, fderiv_matrix_entry_apply hA,
      fderiv_apply hZ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    ring
  · exact fun k _ ↦
      (differentiableAt_matrix_entry hA i k).mul (differentiableAt_pi.mp hZ k)

private theorem partial_mulVec {A : V → M} {Z : V → V} {z : V}
    (hA : DifferentiableAt ℝ A z) (hZ : DifferentiableAt ℝ Z z) (v : V) :
    wirtinger (fun y ↦ A y *ᵥ Z y) z v =
      wirtinger A z v *ᵥ Z z + A z *ᵥ wirtinger Z z v := by
  unfold wirtinger
  erw [fderiv_matrix_mulVec_apply hA hZ v, fderiv_matrix_mulVec_apply hA hZ (I • v)]
  simp only [smul_mulVec, mulVec_smul, sub_mulVec, mulVec_sub, smul_add, smul_sub]
  exact add_sub_add_comm _ _ _ _

namespace IsPositiveForm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {w : ↥(closedForms n X)}

private theorem partial_log_det (hw : IsPositiveForm w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (v : V) :
    holomorphicPart (fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z) v =
      ((metricMatrix w e z)⁻¹ * wirtinger (metricMatrix w e) z v).trace := by
  rw [wirtinger, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul,
    trace_smul, trace_sub, trace_smul]
  erw [← hw.log_det_fderiv e hz v, ← hw.log_det_fderiv e hz (I • v)]
  apply Complex.ext <;>
    simp [holomorphicPart, smul_eq_mul, inv_mul_eq_div, div_ofNat_re, div_ofNat_im]

private theorem sum_partial_metric (hw : IsPositiveForm w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (v : V) :
    (∑ i, ((metricMatrix w e z)⁻¹ *ᵥ (wirtinger (metricMatrix w e) z (Pi.single i 1) *ᵥ v)) i) =
      holomorphicPart (fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z) v := by
  rw [← partialCoeffs_dotProduct]
  simp only [mulVec_mulVec]
  simp only [mulVec, dotProduct, partialCoeffs, hw.partial_log_det e hz]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diag_apply, Matrix.mul_apply, metricMatrix_wirtinger_symm w e hz i k]

/-- Divergence for the metric density, tested against any vector
field with a given metric-dual column near the point. -/
theorem fiberDivergence_metric (hw : IsPositiveForm w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) {Z b : V → V} (hZ : DifferentiableAt ℝ Z z)
    (hb : b =ᶠ[𝓝 z] fun y ↦ metricMatrix w e y *ᵥ Z y) :
    fiberDivergence (fun y ↦ Real.log (metricMatrix w e y).det.re) Z z =
      ∑ i, ((metricMatrix w e z)⁻¹ *ᵥ wirtinger b z (Pi.single i 1)) i := by
  have hA := (metricMatrix_smooth w e hz).differentiableAt (by simp)
  have hdet : IsUnit (metricMatrix w e z).det := isUnit_iff_ne_zero.mpr (hw.posDef e hz).det_pos.ne'
  have he (v : V) : wirtinger b z v =
      wirtinger (fun y ↦ metricMatrix w e y *ᵥ Z y) z v := by
    rw [wirtinger, wirtinger, hb.fderiv_eq]
  rw [fiberDivergence, ← hw.sum_partial_metric e hz, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [he, partial_mulVec hA hZ, mulVec_add,
    mulVec_mulVec (wirtinger Z z _) _ _, Matrix.nonsing_inv_mul _ hdet, one_mulVec, Pi.add_apply]

end IsPositiveForm
end LeanGeometry.Kahler
