module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Jacobi's formula for KAWA §§2–3

We differentiate as an identity of maps on an arbitrary real normed space.
The adjugate version is valid at singular matrices as well.
-/

public section
namespace KAWA

open Matrix Finset
open scoped Matrix.Norms.Elementwise

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → Matrix (Fin n) (Fin n) ℂ} {e : E}

/-- The differential of the determinant by expansion along the differentiated column.
No regularity is required away from the point and the matrix may be singular. -/
theorem fderiv_det_adjugate_apply (hf : DifferentiableAt ℝ f e) (v : E) :
    fderiv ℝ (fun y ↦ (f y).det) e v =
      ((f e).adjugate * fderiv ℝ f e v).trace := by
  let entry (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j).comp
      (ContinuousLinearMap.proj i)
  have hd (i j : Fin n) : HasFDerivAt (fun y ↦ f y i j)
      ((entry i j).comp (fderiv ℝ f e)) e :=
    (entry i j).hasFDerivAt.comp e hf.hasFDerivAt
  have hp (σ : Equiv.Perm (Fin n)) :=
    (HasFDerivAt.finsetProd (u := univ) fun i _ ↦ hd (σ i) i).const_mul
      ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hs := HasFDerivAt.fun_sum (u := univ) fun σ _ ↦ hp σ
  simp only [← Matrix.det_apply'] at hs
  rw [hs.fderiv]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change _ = ((f e).adjugate *ᵥ (fun j ↦ fderiv ℝ f e v j i)) i
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg (_ * ·) ?_
  rw [← Finset.prod_erase_mul univ _ (mem_univ i), Matrix.updateCol_self]
  exact congrArg (· * _) (Finset.prod_congr rfl fun j hj ↦
    (Matrix.updateCol_ne (Finset.mem_erase.mp hj).1).symm)

/-- Jacobi's determinant formula for a differentiable family of complex matrices. -/
theorem fderiv_det_apply (hf : DifferentiableAt ℝ f e) (hi : IsUnit (f e).det) (v : E) :
    fderiv ℝ (fun y ↦ (f y).det) e v =
      (f e).det * ((f e)⁻¹ * fderiv ℝ f e v).trace := by
  have ha : (f e).adjugate = (f e).det • (f e)⁻¹ := by
    calc
      (f e).adjugate = (f e).adjugate * (f e) * (f e)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hi, Matrix.mul_one]
      _ = (f e).det • (f e)⁻¹ := by
        rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [fderiv_det_adjugate_apply hf, ha, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

open scoped ContDiff
variable {t : ℝ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- Jacobi's formula for a curve on an arbitrary time set. -/
theorem hasDerivWithinAt_det {A : ℝ → M} {B : M} {s : Set ℝ}
    (hd : HasDerivWithinAt A B s t) (hi : IsUnit (A t).det) :
    HasDerivWithinAt (fun y ↦ (A y).det) ((A t).det * ((A t)⁻¹ * B).trace) s t := by
  have hdet : ContDiffAt ℝ ∞ (fun m : M ↦ m.det) (A t) := by
    have he : ContDiffAt ℝ ∞ (fun m : M ↦ (m : Fin n → Fin n → ℂ)) (A t) := contDiffAt_id
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦
      contDiffAt_pi.mp (contDiffAt_pi.mp he (σ i)) i)
  have hj := fderiv_det_apply (f := id) (e := A t) differentiableAt_id hi B
  have hid : fderiv ℝ (@id M) (A t) B = B := by
    exact congrArg (fun F : M →L[ℝ] M ↦ F B) (fderiv_id (𝕜 := ℝ) (x := A t))
  have he : fderiv ℝ (fun y : M ↦ y.det) (A t) B = (A t).det * ((A t)⁻¹ * B).trace :=
    hj.trans (congrArg (fun u : M ↦ (A t).det * ((A t)⁻¹ * u).trace) hid)
  rw [← he]
  exact (hdet.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt t hd

end KAWA
