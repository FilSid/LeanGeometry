module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Equality in the horizontal volume estimate

The Schur complement is the horizontal metric of the submersion.
Equality of the two volumes identifies it even when the limiting
base form was initially only assumed semidefinite.
-/

public section
namespace LeanGeometry.Kahler

open Matrix Unitary
open scoped ComplexOrder MatrixOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem zero_of_det_one_add {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (he : (1 + A).det = 1) : A = 0 := by
  let U := conjStarAlgAut ℂ _ hA.isHermitian.eigenvectorUnitary
  let d : ι → ℂ := RCLike.ofReal ∘ hA.isHermitian.eigenvalues
  have ha : A = U (diagonal d) := hA.isHermitian.spectral_theorem
  have hd : 1 + A = U (1 + diagonal d) := by rw [map_add, map_one, ← ha]
  rw [hd] at he
  unfold U at he
  rw [conjStarAlgAut_apply, det_mul_comm, ← Matrix.mul_assoc, coe_star_mul_self,
    Matrix.one_mul, ← diagonal_one, diagonal_add, det_diagonal] at he
  have hn (i : ι) : 1 ≤ (1 + d) i :=
    le_add_of_nonneg_right (RCLike.ofReal_nonneg.mpr (hA.eigenvalues_nonneg i))
  have h : d = 0 := by
    funext i
    have hi := Finset.mul_prod_erase Finset.univ (1 + d) (Finset.mem_univ i)
    have hp := Finset.one_le_prod₀ (s := Finset.univ.erase i) (fun j _ ↦ hn j)
    have hu := (le_mul_of_one_le_right (zero_le_one.trans (hn i)) hp).trans_eq (hi.trans he)
    have ha' : 1 + d i = (1 : ℂ) := le_antisymm hu (hn i)
    exact add_left_cancel (ha'.trans (add_zero _).symm)
  rw [ha, h, show diagonal (0 : ι → ℂ) = 0 from diagonal_zero, map_zero]

private theorem eq_of_order_det_eq {A B : Matrix ι ι ℂ} (hA : A.PosDef)
    (hAB : A ≤ B) (hd : B.det = A.det) : B = A := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hAB)
  have he : B = A + Rᴴ * R := by rw [← star_eq_conjTranspose, ← hR, add_sub_cancel]
  rw [he, Matrix.det_add_mul _ _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)] at hd
  have h := zero_of_det_one_add (hA.posSemidef.inv.mul_mul_conjTranspose_same R)
    (mul_left_cancel₀ hA.det_pos.ne' (hd.trans (mul_one _).symm))
  have hz : Rᴴ = 0 := by
    have hv (v : ι → ℂ) : Rᴴ *ᵥ v = 0 := by
      by_contra ne
      have hp := hA.inv.dotProduct_mulVec_pos ne
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
        conjTranspose_conjTranspose, h, zero_mulVec, dotProduct_zero] at hp
      exact (lt_irrefl _ hp)
    ext i j
    simpa using congrFun (hv (Pi.single j 1)) i
  rw [he, hz, Matrix.zero_mul, add_zero]

/-- The horizontal metric equals the semidefinite lower bound
when the total density equals the product density. -/
theorem schur_eq_of_det_eq {A H : Matrix ι ι ℂ} {B : Matrix ι κ ℂ} {D : Matrix κ κ ℂ}
    (hA : A.PosSemidef) (hD : D.PosDef) (hT : (fromBlocks H B Bᴴ D).PosDef)
    (hr : (fromBlocks (H - A) B Bᴴ D).PosSemidef)
    (hd : (fromBlocks H B Bᴴ D).det.re = D.det.re * A.det.re) :
    H - B * D⁻¹ * Bᴴ = A ∧ A.PosDef := by
  let := hD.isUnit.invertible
  have ht := hT.det_pos
  have hpos : 0 < A.det.re := pos_of_mul_pos_right
    (hd ▸ (Complex.pos_iff.mp ht).1) (Complex.pos_iff.mp hD.det_pos).1.le
  have hA' := hA.posDef_iff_det_ne_zero.mpr (fun h ↦ by simp [h] at hpos)
  have he : (fromBlocks H B Bᴴ D).det = D.det * A.det := by
    have hi := (Complex.nonneg_iff.mp hD.det_pos.le).2
    have hj := (Complex.nonneg_iff.mp hA'.det_pos.le).2
    apply Complex.ext
    · rw [Complex.mul_re, ← hi, zero_mul, sub_zero, hd]
    rw [Complex.mul_im, ← hi, ← hj, zero_mul, mul_zero, add_zero]
    exact (Complex.nonneg_iff.mp ht.le).2.symm
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv] at he
  have hl := (Matrix.PosDef.fromBlocks₂₂ (H - A) B hD).mp hr
  rw [sub_right_comm] at hl
  exact ⟨eq_of_order_det_eq hA' (sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr hl))
    (mul_left_cancel₀ hD.det_pos.ne' he),hA'⟩

end LeanGeometry.Kahler
