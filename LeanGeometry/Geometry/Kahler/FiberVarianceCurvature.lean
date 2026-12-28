module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Pointwise inequalities for the weighted Bochner argument

Cauchy's inequality only needs a semidefinite curvature matrix.
The derivative term is positive once its lowering by the metric
is symmetric in the two antiholomorphic indices.
-/

public section
namespace LeanGeometry.Kahler

open Matrix Complex
open scoped ComplexOrder MatrixOrder InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => (ι → ℂ)
local notation "M" => Matrix ι ι ℂ

/-- The mixed curvature term against two vectors satisfies the
Cauchy inequality even when the curvature has a nontrivial kernel. -/
theorem norm_curvature_pair_sq_le {R : M} (hR : R.PosSemidef) (u v : V) :
    ‖star u ⬝ᵥ (R *ᵥ v)‖ ^ 2 ≤
      (star u ⬝ᵥ (R *ᵥ u)).re * (star v ⬝ᵥ (R *ᵥ v)).re := by
  obtain ⟨A, he⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hR.nonneg
  let q (x : V) : EuclideanSpace ℂ ι := WithLp.toLp 2 (A *ᵥ x)
  have h (x y : V) : star x ⬝ᵥ (R *ᵥ y) = ⟪q x, q y⟫_ℂ := by
    rw [he, star_eq_conjTranspose, ← mulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm (WithLp.ofLp (q y))]
    change _ = star (A *ᵥ x) ⬝ᵥ (A *ᵥ y)
    rw [star_mulVec, ← dotProduct_mulVec]
  have hr (x : V) : (star x ⬝ᵥ (R *ᵥ x)).re = ‖q x‖ ^ 2 := by
    rw [h, inner_self_eq_norm_sq_to_K]
    change ((‖q x‖ : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, ofReal_re]
  rw [hr, hr, h, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

/-- For the antiholomorphic derivative B of the metric dual of ∂̄u,
the symmetry concerns G B, not B individually. -/
theorem bochner_trace_nonneg {G B : M} (hG : G.PosDef) (h : (G * B)ᵀ = G * B) :
    0 ≤ (B * Bᵀᴴ).trace := by
  have ht := hG.transpose
  have hu : IsUnit Gᵀ.det := isUnit_iff_ne_zero.mpr ht.det_pos.ne'
  have he : Bᵀ = G * B * (Gᵀ)⁻¹ := by
    rw [← h, transpose_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  let A := B * (Gᵀ)⁻¹ * Bᴴ
  have hA : A.PosSemidef := ht.inv.posSemidef.mul_mul_conjTranspose_same B
  have hp : 0 ≤ (G * A).trace := by
    obtain ⟨R, _, hr⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp hG.isStrictlyPositive
    have hr' := (hA.conjTranspose_mul_mul_same R).trace_nonneg
    rwa [trace_mul_cycle, ← star_eq_conjTranspose, ← hr] at hr'
  rw [he, conjTranspose_mul, conjTranspose_mul, ht.inv.isHermitian.eq, hG.isHermitian.eq,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]
  exact hp

end LeanGeometry.Kahler
