module

public import Mathlib.Analysis.Matrix.Order
import LeanGeometry.Analysis.Matrix.DeterminantOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # A uniform determinant estimate for collapsing fibers

In the matrix step of Xu–Zhang Lemma 3.4 one needs the sum of the positive
higher-order remainder terms. Here we estimate the entire determinant
difference at once, using local Lipschitz continuity on a compact ball
of horizontal matrices. The estimate does not deteriorate as the vertical
block collapses or as the base form becomes singular.
-/

public section
namespace LeanGeometry.Kahler
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Elementwise

variable {ι : Type*} [Fintype ι]

private theorem norm_le_trace_of_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    ‖A‖ ≤ A.trace.re := by
  have ht := (Complex.nonneg_iff.mp hA.trace_nonneg).1
  have hd (i : ι) : (A i i).re ≤ A.trace.re :=
    (Complex.le_def.mp (Finset.single_le_sum (f := fun k ↦ A k k)
      (fun _ _ ↦ hA.diag_nonneg) (Finset.mem_univ i))).1
  refine (Matrix.norm_le_iff ht).mpr fun i j ↦ (sq_le_sq₀ (norm_nonneg _) ht).mp ?_
  have hm := (hA.submatrix ![i,j]).det_nonneg
  rw [Matrix.det_fin_two, sub_nonneg] at hm
  change A i j * A j i ≤ A i i * A j j at hm
  rw [← hA.isHermitian.apply j i, Complex.star_def, Complex.mul_conj] at hm
  have h := (Complex.le_def.mp hm).1
  rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.mul_re,
    ← (Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))).2, zero_mul, sub_zero] at h
  rw [sq A.trace.re]
  exact h.trans (mul_le_mul (hd i) (hd j) (Complex.nonneg_iff.mp hA.diag_nonneg).1 ht)

private theorem det_increment_bound (ι : Type*) [Fintype ι] [DecidableEq ι] (C : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ A S : Matrix ι ι ℂ, A.PosSemidef → S.PosSemidef →
      (A + S).trace.re ≤ C →
      0 ≤ (A + S).det.re - A.det.re ∧ (A + S).det.re - A.det.re ≤ L * S.trace.re := by
  have hd : ContDiff ℝ 1 (fun M : Matrix ι ι ℂ ↦ M.det) := by
    have he : ContDiff ℝ 1 (fun M : Matrix ι ι ℂ ↦ (M : ι → ι → ℂ)) := contDiff_id
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦
      contDiff_pi.mp (contDiff_pi.mp he (σ i)) i)
  obtain ⟨L, hL⟩ := hd.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Matrix ι ι ℂ) C) (isCompact_closedBall _ _)
  refine ⟨L, L.coe_nonneg, ?_⟩
  intro A S hA hS htr
  have hAS := hA.add hS
  constructor
  · apply sub_nonneg.mpr
    by_cases h : A.det = 0
    · rw [h, Complex.zero_re]
      exact (Complex.nonneg_iff.mp hAS.det_nonneg).1
    exact (Complex.le_def.mp (KAWA.det_le_det_of_posDef (hA.posDef_iff_det_ne_zero.mpr h)
      (le_add_of_nonneg_right (Matrix.nonneg_iff_posSemidef.mpr hS)))).1
  have ht : A.trace.re ≤ C := by
    rw [Matrix.trace_add, Complex.add_re] at htr
    exact le_trans (le_add_of_nonneg_right (Complex.nonneg_iff.mp hS.trace_nonneg).1) htr
  have h := hL.dist_le_mul (A + S)
    (mem_closedBall_zero_iff.mpr ((norm_le_trace_of_posSemidef hAS).trans htr)) A
    (mem_closedBall_zero_iff.mpr ((norm_le_trace_of_posSemidef hA).trans ht))
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at h
  rw [← Complex.sub_re]
  exact (Complex.re_le_norm _).trans (h.trans (mul_le_mul_of_nonneg_left
    (norm_le_trace_of_posSemidef hS) L.coe_nonneg))

/-- In a horizontal orthonormal frame, the error in the block determinant
is bounded by the vertical determinant times the Schur trace. The constant
is chosen before the vertical dimension and all matrix blocks. -/
theorem exists_det_fromBlocks_sub_le_trace (ι : Type*) [Fintype ι] [DecidableEq ι] (C : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {κ : Type*} [Fintype κ] [DecidableEq κ]
      (A H : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (D : Matrix κ κ ℂ),
      A.PosSemidef → (fromBlocks H B Bᴴ D).PosSemidef → D.PosDef →
      (A + H).trace.re ≤ C →
      0 ≤ (fromBlocks (A + H) B Bᴴ D).det.re - D.det.re * A.det.re ∧
      (fromBlocks (A + H) B Bᴴ D).det.re - D.det.re * A.det.re ≤
        L * (D.det.re * (H - B * D⁻¹ * Bᴴ).trace.re) := by
  obtain ⟨L, hL, hbound⟩ := det_increment_bound ι C
  refine ⟨L, hL, ?_⟩
  intro κ _ _ A H B D hA hη hD htr
  let := hD.isUnit.invertible
  have hS := (Matrix.PosDef.fromBlocks₂₂ H B hD).mp hη
  have hP := hD.inv.posSemidef.mul_mul_conjTranspose_same B
  have ht : (A + (H - B * D⁻¹ * Bᴴ)).trace.re ≤ C := by
    rw [← add_sub_assoc, Matrix.trace_sub, Complex.sub_re]
    exact (sub_le_self _ (Complex.nonneg_iff.mp hP.trace_nonneg).1).trans htr
  obtain ⟨h₀,h₁⟩ := hbound A _ hA hS ht
  obtain ⟨hd,hi⟩ := Complex.nonneg_iff.mp hD.det_pos.le
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, add_sub_assoc, Complex.mul_re,
    ← hi, zero_mul, sub_zero, ← mul_sub, mul_left_comm L]
  exact ⟨mul_nonneg hd h₀, mul_le_mul_of_nonneg_left h₁ hd⟩

end LeanGeometry.Kahler
