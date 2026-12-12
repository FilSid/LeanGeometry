module

public import LeanGeometry.GMT.QValued.Matching
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic.Linarith

/-! # No crossing for an optimal matching

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
§3.6.2, pp. 51–52. In the one-dimensional comparison argument, two
affine sheets that meet in the interior must coincide. A collision at
an endpoint alone does not have this consequence.
-/

public section
namespace LeanGeometry.QValued
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : ℕ}

/-- Comparing the squared matching cost with a transposition gives
monotonicity of the pairs of endpoints, including repeated sheets. -/
theorem optimal_pairing_monotone (A B : Fin Q → E)
    (hopt : ∀ σ : Equiv.Perm (Fin Q), pairingCost A B ≤ pairingCost A (B ∘ σ))
    (i j : Fin Q) : 0 ≤ ⟪A i - A j, B i - B j⟫_ℝ := by
  by_cases hij : i = j
  · simp [hij]
  let c (k : Fin Q) := dist (A k) (B (Equiv.swap i j k)) ^ 2 - dist (A k) (B k) ^ 2
  have hsum : 0 ≤ ∑ k, c k := by
    have h := hopt (Equiv.swap i j)
    rw [pairingCost_eq, pairingCost_eq] at h
    dsimp only [c]
    rw [Finset.sum_sub_distrib]
    exact sub_nonneg.mpr ((Real.sqrt_le_sqrt_iff
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h)
  have hrest : ∑ k ∈ ({i, j} : Finset (Fin Q)), c k = ∑ k, c k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [c, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
  rw [← hrest, Finset.sum_pair hij] at hsum
  simp only [c, Equiv.swap_apply_left, Equiv.swap_apply_right, dist_eq_norm,
    norm_sub_sq_real] at hsum
  simp only [inner_sub_left, inner_sub_right]
  linarith only [hsum]

/-- If two branches of the affine interpolation of an optimal matching
meet at a common interior time, their two pairs of endpoints agree. -/
theorem optimal_pairing_no_crossing (A B : Fin Q → E)
    (hopt : ∀ σ : Equiv.Perm (Fin Q), pairingCost A B ≤ pairingCost A (B ∘ σ))
    {i j : Fin Q} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (he : AffineMap.lineMap (A i) (B i) t = AffineMap.lineMap (A j) (B j) t) :
    A i = A j ∧ B i = B j := by
  have hmono := optimal_pairing_monotone A B hopt i j
  rw [← sub_eq_zero, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
    add_sub_add_comm, ← smul_sub, ← smul_sub] at he
  have hzero := congrArg (fun z : E => ⟪A i - A j, z⟫_ℝ) he
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    inner_zero_right] at hzero
  have hA : A i = A j := by
    by_contra hne
    have hpos := mul_pos (sub_pos.mpr ht.2)
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
    exact (ne_of_gt (add_pos_of_pos_of_nonneg hpos (mul_nonneg ht.1.le hmono))) hzero
  rw [hA, sub_self, smul_zero, zero_add] at he
  exact ⟨hA, sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left ht.1.ne')⟩

end LeanGeometry.QValued
