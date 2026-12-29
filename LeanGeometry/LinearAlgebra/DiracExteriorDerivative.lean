module

public import LeanGeometry.LinearAlgebra.DiracExterior
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Differential of the exterior representation

With the elementwise norm, left multiplication by a column is a continuous
bilinear map. Finite products give analyticity, and differentiating the
intertwining relation gives a Leibniz rule valid even at singular matrices.
-/

public section
noncomputable section

namespace LeanGeometry.Exterior

open Matrix
open scoped Matrix.Norms.Elementwise ContDiff

variable {n : ℕ}

private def columnLeft (i : Fin n) : M n →L[ℂ] Spin n →L[ℂ] Spin n :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    ((LinearMap.mul ℂ (Spin n)).comp (columnCreate i)))

private theorem contDiff_word (l : List (Fin n)) :
    ContDiff ℂ ω (fun A : M n ↦ (l.map fun i ↦ columnCreate i A).prod) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih => exact (columnLeft i).contDiff.clm_apply ih

theorem contDiff_lift_complex (n : ℕ) : ContDiff ℂ ω (lift (n := n)) := by
  refine contDiff_pi.mpr fun I ↦ contDiff_pi.mpr fun J ↦ ?_
  exact contDiff_pi.mp (contDiff_pi.mp (contDiff_word (J.sort (· ≤ ·))) I) ∅

theorem contDiff_lift (n : ℕ) : ContDiff ℝ ∞ (lift (n := n)) :=
  ((contDiff_lift_complex n).restrict_scalars ℝ).of_le le_top

private theorem fderiv_lift_empty (A B : M n) (I : Finset (Fin n)) :
    fderiv ℂ lift A B I ∅ = 0 := by
  let e : Spin n →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Finset (Fin n) ↦ ℂ) ∅).comp
      (ContinuousLinearMap.proj I)
  have h := e.hasFDerivAt.comp A ((contDiff_lift_complex n).differentiable
    WithTop.top_ne_coe A).hasFDerivAt
  have h' : HasFDerivAt (e ∘ lift) (0 : M n →L[ℂ] ℂ) A :=
    (hasFDerivAt_const (if I = ∅ then (1 : ℂ) else 0) A).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun X ↦ lift_apply_empty X I)
  exact congrArg (fun d : M n →L[ℂ] ℂ ↦ d B) (h.unique h')

private theorem fderiv_lift_mul_create (A B : M n) (i : Fin n) :
    fderiv ℂ lift A B * create i =
      columnCreate i A * fderiv ℂ lift A B + columnCreate i B * lift A := by
  let R : Spin n →L[ℂ] Spin n := LinearMap.toContinuousLinearMap (LinearMap.mulRight ℂ (create i))
  have h := ((contDiff_lift_complex n).differentiable WithTop.top_ne_coe A).hasFDerivAt
  have e := (R.hasFDerivAt.comp A h).unique
    (((columnLeft i).hasFDerivAt.clm_apply h).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun X ↦ lift_mul_create_eq X i))
  exact congrArg (fun d : M n →L[ℂ] Spin n ↦ d B) e

private theorem create_mul_columnCreate (A : M n) (i k : Fin n) :
    create i * columnCreate k A = -(columnCreate k A * create i) := by
  simp only [columnCreate_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eq_neg_of_add_eq_zero_left (create_create_add i j), smul_neg]

private theorem replacement_mul_create (A : M n) (i j k : Fin n) :
    create i * lift A * annihilate j * create k =
      columnCreate k A * (create i * lift A * annihilate j) +
        if j = k then create i * lift A else 0 := by
  rw [Matrix.mul_assoc, eq_sub_of_add_eq (annihilate_create_add j k), Matrix.mul_sub,
    mul_ite, Matrix.mul_one, Matrix.mul_zero, ← Matrix.mul_assoc (create i * lift A),
    Matrix.mul_assoc (create i), lift_mul_create_eq, ← Matrix.mul_assoc,
    create_mul_columnCreate, Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add,
    add_comm, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

private def replacements (A B : M n) : Spin n :=
  ∑ i, ∑ j, B i j • (create i * lift A * annihilate j)

private theorem replacements_mul_create (A B : M n) (k : Fin n) :
    replacements A B * create k =
      columnCreate k A * replacements A B + columnCreate k B * lift A := by
  simp only [replacements, Matrix.sum_mul, Matrix.smul_mul, replacement_mul_create, smul_add,
    smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.mul_sum, Matrix.mul_smul]
  rw [columnCreate_apply k B, Matrix.sum_mul]
  simp only [Matrix.smul_mul]

/-- Leibniz rule in all degrees, with no invertibility hypothesis. -/
theorem fderiv_lift_complex (A B : M n) :
    fderiv ℂ lift A B = ∑ i, ∑ j, B i j • (create i * lift A * annihilate j) := by
  change fderiv ℂ lift A B = replacements A B
  apply sub_eq_zero.mp
  refine eq_zero_of_mul_create _ (fun i ↦ columnCreate i A) (fun I ↦ ?_) (fun i ↦ ?_)
  · simp only [Matrix.sub_apply, fderiv_lift_empty, replacements, Matrix.sum_apply,
      Matrix.smul_apply, mul_annihilate_apply, Finset.notMem_empty, ite_false, smul_zero,
      Finset.sum_const_zero, sub_self]
  · rw [Matrix.sub_mul, fderiv_lift_mul_create, replacements_mul_create,
      add_sub_add_right_eq_sub, Matrix.mul_sub]

theorem fderiv_lift (A B : M n) :
    fderiv ℝ lift A B = ∑ i, ∑ j, B i j • (create i * lift A * annihilate j) := by
  erw [((contDiff_lift_complex n).differentiable WithTop.top_ne_coe A).fderiv_restrictScalars ℝ]
  exact fderiv_lift_complex A B

theorem fderiv_lift_mul (A B : M n) :
    fderiv ℝ lift A (A * B) = lift A * infinitesimal B := by
  rw [fderiv_lift, infinitesimal_apply, Finset.sum_comm, Finset.sum_comm (f := fun i j ↦
    B i j • (create i * annihilate j)), Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := congrArg (fun X : Spin n ↦ X * annihilate j) (lift_mul_columnCreate A B j).symm
  simp only [columnCreate_apply, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.mul_assoc] at h
  simp only [Matrix.mul_assoc, Matrix.mul_sum, Matrix.mul_smul]
  exact h

/-- The logarithmic derivative of the exterior action is the infinitesimal action
of the logarithmic derivative. -/
theorem fderiv_lift_of_isUnit {A : M n} (hA : IsUnit A) (B : M n) :
    fderiv ℝ lift A B = lift A * infinitesimal (A⁻¹ * B) := by
  rw [← fderiv_lift_mul, Matrix.mul_nonsing_inv_cancel_left _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp hA)]

end LeanGeometry.Exterior
end
end
