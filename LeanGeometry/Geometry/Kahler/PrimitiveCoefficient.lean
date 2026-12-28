module

public import LeanGeometry.Geometry.Kahler.MixedDet
public import Mathlib.Analysis.Matrix.Order
import LeanGeometry.Geometry.Kahler.PrimitivePencil
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Polynomial.Roots

/-! # The first mixed coefficient of a collapsing metric

The coefficient of degree one below the horizontal dimension in
the determinant of the metric plus a scalar multiple of the flat
base form equals the vertical determinant times the Schur trace.
The identity keeps the binomial factor in the normalized mixed
determinant convention.
-/

public section
namespace LeanGeometry.Kahler

open Matrix Polynomial KAWA
open scoped ComplexOrder

variable {n d r : ℕ}
local notation "M(" k ")" => Matrix (Fin k) (Fin k) ℂ

private noncomputable def pencil (Q A : M(n)) : ℂ[X] :=
  ∑ S : Finset (Fin n), C (mixedDet (fun i ↦ if i ∈ S then Q else A)) * X ^ S.card

private theorem pencil_eval (Q A : M(n)) (t : ℂ) :
    (pencil Q A).eval t = (A + t • Q).det := by
  let v := fun _ : Fin n ↦ Q
  let u := fun _ : Fin n ↦ A
  have he : (fun _ : Fin n ↦ A + t • Q) = t • v + u := by
    funext i
    exact add_comm _ _
  rw [← mixedDet_const,he,mixedDet.map_add_univ]
  simp only [pencil,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [multilinear_piecewise_smul, mul_comm]
  rfl

private theorem pencil_coeff (Q A : M(n)) (S : Finset (Fin n)) :
    (pencil Q A).coeff S.card = (n.choose S.card : ℂ) *
      mixedDet (fun i ↦ if i ∈ S then Q else A) := by
  rw [pencil, Polynomial.finsetSum_coeff, ← Finset.powerset_univ]
  simp only [Polynomial.coeff_C_mul_X_pow,eq_comm (a := S.card),
    ← Finset.sum_filter, ← Finset.powersetCard_eq_filter,mixedDet_apply]
  rw [← Finset.sum_div, sum_powersetCard_topWedgeCoeff Q A S.card S rfl,mul_div_assoc]

private theorem pencil_blocks (σ : Fin n ≃ Fin d ⊕ Fin r)
    {Q A : M(n)} {H : M(d)} {B : Matrix (Fin d) (Fin r) ℂ} {D : M(r)}
    (hQ : Q.submatrix σ.symm σ.symm = fromBlocks 1 0 0 0)
    (hA : A.submatrix σ.symm σ.symm = fromBlocks H B Bᴴ D) (hD : D.PosDef) :
    pencil Q A = C D.det * (-(H - B * D⁻¹ * Bᴴ)).charpoly := by
  let := hD.isUnit.invertible
  refine Polynomial.funext fun t ↦ ?_
  rw [pencil_eval,eval_mul,eval_C,eval_charpoly,sub_neg_eq_add,
    ← det_submatrix_equiv_self σ.symm]
  change (A.submatrix σ.symm σ.symm + t • Q.submatrix σ.symm σ.symm).det = _
  rw [hA,hQ,fromBlocks_smul,fromBlocks_add,smul_zero,smul_zero,smul_zero,add_zero,add_zero,
    add_zero,det_fromBlocks₂₂,invOf_eq_nonsing_inv]
  have hs : t • (1 : M(d)) = Matrix.scalar _ t := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply,hij]
  rw [hs, add_comm H,add_sub_assoc]

/-- Testing the product metric against all but one horizontal slot
extracts the first Schur trace, with no higher-order terms. -/
theorem mixedDet_eq_schur_trace (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    {Q A : M(n)} {H : M(d)} {B : Matrix (Fin d) (Fin r) ℂ} {D : M(r)}
    (hQ : Q.submatrix σ.symm σ.symm = fromBlocks 1 0 0 0)
    (hA : A.submatrix σ.symm σ.symm = fromBlocks H B Bᴴ D) (hD : D.PosDef)
    (S : Finset (Fin n)) (hS : S.card = d - 1) :
    (n.choose S.card : ℝ) * (mixedDet (fun i ↦ if i ∈ S then Q else A)).re =
      D.det.re * (H - B * D⁻¹ * Bᴴ).trace.re := by
  have : NeZero d := ⟨hd.ne'⟩
  have hc := pencil_coeff Q A S
  rw [pencil_blocks σ hQ hA hD,coeff_C_mul] at hc
  have ht := Matrix.trace_eq_neg_charpoly_coeff (-(H - B * D⁻¹ * Bᴴ))
  rw [Fintype.card_fin,← hS,trace_neg,neg_inj] at ht
  rw [← ht] at hc
  have he := congrArg Complex.re hc.symm
  have h := (Complex.nonneg_iff.mp hD.det_pos.le).2
  simpa only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,← h,zero_mul,sub_zero] using he

/-- The highest horizontal coefficient gives the vertical determinant.
In particular it does not depend on the horizontal or mixed blocks. -/
theorem mixedDet_eq_vertical_det (σ : Fin n ≃ Fin d ⊕ Fin r)
    {Q A : M(n)} {H : M(d)} {B : Matrix (Fin d) (Fin r) ℂ} {D : M(r)}
    (hQ : Q.submatrix σ.symm σ.symm = fromBlocks 1 0 0 0)
    (hA : A.submatrix σ.symm σ.symm = fromBlocks H B Bᴴ D) (hD : D.PosDef)
    (S : Finset (Fin n)) (hS : S.card = d) :
    (n.choose S.card : ℝ) * (mixedDet (fun i ↦ if i ∈ S then Q else A)).re =
      D.det.re := by
  have hc := pencil_coeff Q A S
  rw [pencil_blocks σ hQ hA hD,coeff_C_mul] at hc
  have ht := (-(H - B * D⁻¹ * Bᴴ)).charpoly_monic.coeff_natDegree
  rw [charpoly_natDegree_eq_dim,Fintype.card_fin] at ht
  have ht' : (-(H - B * D⁻¹ * Bᴴ)).charpoly.coeff S.card = 1 := by rw [hS]; exact ht
  rw [ht',mul_one] at hc
  simpa only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] using
    congrArg Complex.re hc.symm

end LeanGeometry.Kahler
