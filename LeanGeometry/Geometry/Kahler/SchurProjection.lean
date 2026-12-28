module

public import LeanGeometry.Geometry.Kahler.SchurSaturation
import LeanGeometry.Geometry.Kahler.PrimitiveHorizontal
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # The projection determined by horizontal volume equality

In the adapted frame, the endomorphism of the original metric defined
by the limiting form sends a vector to the horizontal lift of its base
component. The base dimension is its trace, also in the original frame.
-/

public section
namespace LeanGeometry.Kahler

open Matrix
open scoped ComplexOrder

variable {n d r : ℕ}
local notation "M(" k ")" => Matrix (Fin k) (Fin k) ℂ
local notation "Block" => Matrix (Fin d ⊕ Fin r) (Fin d ⊕ Fin r) ℂ

private theorem block_projection {H β : M(d)} {B : Matrix (Fin d) (Fin r) ℂ} {D : M(r)}
    (hD : D.PosDef) (he : H - B * D⁻¹ * Bᴴ = β) :
    ∃ Q : Block, fromBlocks H B Bᴴ D * Q = fromBlocks β 0 0 0 ∧
      Q ^ 2 = Q ∧ Q.trace = (d : ℂ) := by
  refine ⟨fromBlocks 1 0 (-(D⁻¹ * Bᴴ)) 0, ?_, ?_, ?_⟩
  · rw [fromBlocks_multiply, Matrix.mul_one, Matrix.mul_one, Matrix.mul_neg, Matrix.mul_neg,
      ← Matrix.mul_assoc B, ← sub_eq_add_neg, he,
      D.mul_nonsing_inv_cancel_left _ ((Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit)]
    simp
  · simp only [sq, fromBlocks_multiply, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  · simp [trace, Fintype.sum_sum_type]

/-- The limiting endomorphism of a saturated horizontal block is a
projection with trace equal to the base dimension. Neither block has
to be nonempty. -/
theorem projection_trace_of_det_eq (σ : Fin n ≃ Fin d ⊕ Fin r) {G L : M(n)}
    (hG : G.PosDef) (hLpos : L.PosSemidef) (hle : (G - L).PosSemidef)
    (J : M(n)) (hJ : Function.Injective J.mulVec) (β : M(d))
    (hL : (Jᴴ * L * J).submatrix σ.symm σ.symm = fromBlocks β 0 0 0)
    (hdet : let T := (Jᴴ * G * J).submatrix σ.symm σ.symm
      T.det.re = T.toBlocks₂₂.det.re * β.det.re) :
    (G⁻¹ * L) ^ 2 = G⁻¹ * L ∧ (G⁻¹ * L).trace = (d : ℂ) := by
  have hp := hG.conjTranspose_mul_mul_same hJ
  have hdiff := hle.conjTranspose_mul_mul_same J
  rw [Matrix.mul_sub, Matrix.sub_mul] at hdiff
  obtain ⟨hb, hr, hD, hH, hfull⟩ := horizontal_residual_blocks σ
    (hLpos.conjTranspose_mul_mul_same J) hp hdiff hL
  rw [hH] at hfull
  have ht := hp.submatrix σ.symm.injective
  have he := (schur_eq_of_det_eq hb hD (hfull.symm ▸ ht) hr
    (by rw [hfull]; exact hdet)).1
  obtain ⟨Q, hQ, hsq, htr⟩ := block_projection hD he
  rw [hfull] at hQ
  let P := G⁻¹ * L
  let A := J⁻¹ * P * J
  let E := reindexRingEquiv ℂ σ
  have hu := mulVec_injective_iff_isUnit.mp hJ
  have hj := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hg := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  have hA : E A = Q := by
    apply ht.isUnit.mul_right_inj.mp
    rw [hQ, ← hL]
    change E (Jᴴ * G * J) * E A = E (Jᴴ * L * J)
    rw [← map_mul]
    unfold A P
    simp only [Matrix.mul_assoc, J.mul_nonsing_inv_cancel_left _ hj,
      G.mul_nonsing_inv_cancel_left _ hg]
  have hi : A ^ 2 = A := E.injective (by rw [map_pow, hA, hsq])
  have ht' : (E A).trace = A.trace := σ.symm.sum_comp A.diag
  constructor
  · apply hu.mul_left_inj.mp
    change P ^ 2 * J = P * J
    have h := congrArg (fun X ↦ J * X) hi
    simpa only [A, sq, Matrix.mul_assoc, J.mul_nonsing_inv_cancel_left _ hj] using h
  · rw [hA] at ht'
    unfold A at ht'
    rw [trace_mul_cycle, J.mul_nonsing_inv hj, Matrix.one_mul] at ht'
    exact ht'.symm.trans htr

end LeanGeometry.Kahler
