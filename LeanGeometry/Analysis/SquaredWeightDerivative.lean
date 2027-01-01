module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! # Derivatives of centered coordinates with a squared weight -/

namespace LeanGeometry

variable {n : ℕ}
local notation "E" => (Fin n → ℂ)

private theorem fderiv_sq_mul_coord_sub (A : E →L[ℂ] E) (P : E → ℂ)
    (x v : E) (j : Fin n) (hP : DifferentiableAt ℂ P (A x)) :
    fderiv ℂ (fun z ↦ P (A z) ^ 2 * (A z j - x j)) x v =
      P (A x) ^ 2 * A v j + (A x j - x j) *
        (((2 : ℕ) • P (A x)) * fderiv ℂ (fun z ↦ P (A z)) x v) := by
  have h : DifferentiableAt ℂ (fun z ↦ P (A z)) x := hP.comp_continuousLinearMap A x
  let L : E →L[ℂ] ℂ := (ContinuousLinearMap.proj j).comp A
  have hl : HasFDerivAt (fun z ↦ A z j - x j) L x := L.hasFDerivAt.sub_const (x j)
  rw [((h.hasFDerivAt.pow 2).fun_mul hl).fderiv]
  simp [L, smul_eq_mul]

/-- At a fixed point, only the derivative of the centered coordinate contributes. -/
public theorem fderiv_sq_mul_coord_sub_of_fixed (A : E →L[ℂ] E) (P : E → ℂ)
    (x v : E) (j : Fin n) (hP : DifferentiableAt ℂ P (A x)) (ha : A x = x) :
    fderiv ℂ (fun z ↦ P (A z) ^ 2 * (A z j - x j)) x v = P x ^ 2 * A v j := by
  rw [fderiv_sq_mul_coord_sub A P x v j hP, ha, sub_self, zero_mul, add_zero]

/-- At a zero of the weight the squared weight and its derivative both vanish. -/
public theorem fderiv_sq_mul_coord_sub_of_zero (A : E →L[ℂ] E) (P : E → ℂ)
    (x v : E) (j : Fin n) (hP : DifferentiableAt ℂ P (A x)) (hz : P (A x) = 0) :
    fderiv ℂ (fun z ↦ P (A z) ^ 2 * (A z j - x j)) x v = 0 := by
  simp [fderiv_sq_mul_coord_sub A P x v j hP, hz]

end LeanGeometry
