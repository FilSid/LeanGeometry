module

public import LeanGeometry.Geometry.Kahler.MixedDet
import Mathlib.LinearAlgebra.Multilinear.Curry

/-! # Mixed density with one free slot and a short tuple of rows

The signed maximal minors form a vector in the common kernel of the
rows. Contracting the free slot with this vector computes the mixed
determinant. Neither the definition nor the formula requires constant
rank or division by a minor.
-/

public section
namespace LeanGeometry.Kahler

open Matrix

variable {n : ℕ}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

/-- The signed maximal minors of a short family of covectors. -/
@[expose] noncomputable def cofactorVector (U : Fin n → V) : V :=
  fun j ↦ (-1) ^ (j : ℕ) * ((Matrix.of U).submatrix id j.succAbove).det

/-- Completing the rows by one covector gives evaluation on the
cofactor vector. -/
theorem det_cons_cofactorVector (a : V) (U : Fin n → V) :
    (Matrix.of (Fin.cons a U) : Mat).det = a ⬝ᵥ cofactorVector U := by
  rw [det_succ_row_zero, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he : (Matrix.of (Fin.cons a U) : Mat).submatrix Fin.succ j.succAbove =
      (Matrix.of U).submatrix id j.succAbove := by
    ext i k
    simp only [submatrix_apply, of_apply, Fin.cons_succ, id_eq]
  rw [he, of_apply, Fin.cons_zero, cofactorVector, mul_assoc, mul_left_comm]

/-- Each original covector kills the cofactor vector. -/
theorem dotProduct_cofactorVector (U : Fin n → V) (i : Fin n) :
    U i ⬝ᵥ cofactorVector U = 0 := by
  rw [← det_cons_cofactorVector]
  refine det_zero_of_row_eq (Fin.succ_ne_zero i).symm ?_
  funext j
  simp only [of_apply, Fin.cons_zero, Fin.cons_succ]

private theorem rank_one_head (a b : V) (U : Fin n → V) :
    mixedDet (Fin.cons (vecMulVec (star a) b) (fun i ↦ vecMulVec (star (U i)) (U i))) =
      star (a ⬝ᵥ cofactorVector U) * (b ⬝ᵥ cofactorVector U) / (n + 1).factorial := by
  let L : Mat := Matrix.of (Fin.cons a U)
  let R : Mat := Matrix.of (Fin.cons b U)
  have he : (Fin.cons (vecMulVec (star a) b) (fun i ↦ vecMulVec (star (U i)) (U i)) :
      Fin (n + 1) → Mat) = fun i ↦ vecMulVec (Lᴴᵀ i) (R i) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> ext k l <;>
      simp [L, R, vecMulVec_apply]
  rw [he, mixedDet_vecMulVec, det_transpose, det_conjTranspose,
    ← det_cons_cofactorVector, ← det_cons_cofactorVector]

/-- Rank-one factors reduce the free mixed determinant slot to a
single quadratic evaluation, including the case of dependent rows. -/
theorem mixedDet_cofactorVector (A : Mat) (U : Fin n → V) :
    mixedDet (Fin.cons A (fun i ↦ vecMulVec (star (U i)) (U i))) =
      (star (cofactorVector U) ⬝ᵥ (A *ᵥ cofactorVector U)) / (n + 1).factorial := by
  have he : A = ∑ j, vecMulVec (star (Pi.single j (1 : ℂ))) (A j) := by
    ext i k
    simp [Matrix.sum_apply, vecMulVec_apply, Pi.star_single, Pi.single_apply]
  let B := fun i ↦ vecMulVec (star (U i)) (U i)
  change mixedDet.curryLeft A B = _
  conv_lhs => rw [he, map_sum, _root_.sum_apply]
  rw [dotProduct, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MultilinearMap.curryLeft_apply, rank_one_head, single_dotProduct, one_mul]
  rfl

end LeanGeometry.Kahler
