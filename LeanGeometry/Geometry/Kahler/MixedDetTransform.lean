module

public import LeanGeometry.Geometry.Kahler.MixedDet

/-! # Mixed determinant under a change of frame

A simultaneous left and right multiplication is easy to track on outer
products. Expand each matrix in its rows and use multilinearity to
obtain the formula for arbitrary matrices, including singular ones.
-/

public section
namespace LeanGeometry.Kahler

open Matrix

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem transform_outer (U V C D : Mat) :
    mixedDet (fun i ↦ C * vecMulVec (U i) (V i) * D) =
      C.det * D.det * mixedDet (fun i ↦ vecMulVec (U i) (V i)) := by
  simp only [mul_vecMulVec, vecMulVec_mul, ← vecMul_transpose]
  change mixedDet (fun i ↦ vecMulVec ((U * Cᵀ) i) ((V * D) i)) = _
  rw [mixedDet_vecMulVec, mixedDet_vecMulVec, det_mul, det_mul, det_transpose, ← mul_div_assoc]
  congr 1
  ac_rfl

private theorem expand_by_rows (A : Mat) :
    A = ∑ j, vecMulVec ((1 : Mat) j) (A j) := by
  ext k l
  simp [Matrix.sum_apply, vecMulVec_apply, Matrix.one_apply]

/-- Two-sided covariance, with arbitrary common left and right factors. -/
theorem mixedDet_mul_mul (A : Fin n → Mat) (C D : Mat) :
    mixedDet (fun i ↦ C * A i * D) = C.det * D.det * mixedDet A := by
  rw [funext (fun i ↦ expand_by_rows (A i))]
  simp only [Matrix.sum_mul, MultilinearMap.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact transform_outer (Matrix.of fun i ↦ (1 : Mat) (r i)) (Matrix.of fun i ↦ A i (r i)) C D

/-- Under a holomorphic change of frame the multiplier is the squared
norm of the Jacobian determinant. -/
theorem mixedDet_conjTranspose_mul_mul (A : Fin n → Mat) (B : Mat) :
    mixedDet (fun i ↦ Bᴴ * A i * B) = (Complex.normSq B.det : ℂ) * mixedDet A := by
  rw [mixedDet_mul_mul, det_conjTranspose, Complex.normSq_eq_conj_mul_self]
  rfl

end LeanGeometry.Kahler
