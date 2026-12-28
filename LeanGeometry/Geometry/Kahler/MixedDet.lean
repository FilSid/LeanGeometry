module

public import LeanGeometry.Geometry.Complex.WedgeSymmetry

/-! # Normalized mixed determinant

The coordinate coefficient of a product of `n` forms has a factor `n!`
on the diagonal. Dividing it out gives a symmetric multilinear map
which agrees with the determinant on the diagonal, including in degree
zero. For outer products its two signed sums separate.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Equiv

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The polarization of the determinant, with one matrix per factor. -/
@[expose] noncomputable def mixedDet :
    (Fin n → Mat) →ₘₗ[ℂ] ℂ :=
  (n.factorial : ℂ)⁻¹ • ∑ τ : Perm (Fin n), ∑ σ : Perm (Fin n),
    ((Perm.sign τ : ℤ) : ℂ) • ((Perm.sign σ : ℤ) : ℂ) •
      (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap
        (fun i ↦ entryLinearMap ℂ ℂ (σ i) (τ i))

/-- The unnormalized coefficient is expressed in the interleaved
holomorphic and antiholomorphic volume frame. -/
theorem mixedDet_apply (A : Fin n → Mat) :
    mixedDet A = topWedgeCoeff A / n.factorial := by
  simp only [mixedDet, _root_.smul_apply, _root_.sum_apply, smul_eq_mul, div_eq_inv_mul]
  rfl

/-- Reordering factors of bidegree (1,1) preserves the mixed determinant. -/
theorem mixedDet_perm (A : Fin n → Mat) (σ : Perm (Fin n)) :
    mixedDet (A ∘ σ) = mixedDet A := by
  rw [mixedDet_apply, mixedDet_apply, topWedgeCoeff_comp_perm]

/-- The common transpose switches the two sets of indices, so the
coordinate convention for sesquilinear forms makes no difference. -/
theorem mixedDet_transpose (A : Fin n → Mat) :
    mixedDet (fun i ↦ (A i)ᵀ) = mixedDet A := by
  rw [mixedDet_apply, mixedDet_apply]
  unfold topWedgeCoeff
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [transpose_apply]
  rw [mul_left_comm]

/-- All factors equal recovers the ordinary determinant. -/
theorem mixedDet_const (A : Mat) :
    mixedDet (fun _ : Fin n ↦ A) = A.det := by
  rw [mixedDet_apply, topWedgeCoeff_self, mul_div_cancel_left₀]
  exact_mod_cast n.factorial_ne_zero

/-- One distinguished factor gives the trace in the background matrix. -/
theorem mixedDet_one_slot (k : Fin n) (A G : Mat) (hG : G.det ≠ 0) :
    (n : ℂ) * mixedDet (fun i ↦ if i = k then A else G) = (G⁻¹ * A).trace * G.det := by
  rw [mixedDet_apply, ← mul_div_assoc, topWedgeCoeff_mixed k A G hG, mul_div_assoc,
    ← mixedDet_apply, mixedDet_const]

/-- Each of the two alternating expansions gives an ordinary determinant
when every matrix is an outer product of the corresponding rows. -/
theorem mixedDet_vecMulVec (U V : Mat) :
    mixedDet (fun i ↦ vecMulVec (U i) (V i)) = U.det * V.det / n.factorial := by
  rw [mixedDet_apply, mul_comm U.det, ← det_transpose U, ← det_transpose V,
    det_apply', det_apply', Finset.sum_mul]
  unfold topWedgeCoeff
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [transpose_apply, vecMulVec_apply, Finset.prod_mul_distrib]
  ac_rfl

/-- For positive rank-one factors from the rows of `B`, the numerator
is the squared complex Jacobian and the denominator remains `n!`. -/
theorem mixedDet_rank_one (B : Mat) :
    mixedDet (fun i ↦ vecMulVec (star (B i)) (B i)) =
      (Complex.normSq B.det : ℂ) / n.factorial := by
  change mixedDet (fun i ↦ vecMulVec (Bᴴᵀ i) (B i)) = _
  rw [mixedDet_vecMulVec, det_transpose, det_conjTranspose, Complex.normSq_eq_conj_mul_self]
  rfl

end LeanGeometry.Kahler
