module

public import LeanGeometry.Analysis.Polynomial.VolumeGrowth

/-! # Comparing exponents of powers bounded on a ray -/

public section
namespace KAWA

theorem VolumeGrowth.le_of_power_bounds {d k : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : ∀ t : ℝ, 0 ≤ t → A⁻¹ * (t+1)^d ≤ B * (t+1)^k) : d ≤ k := by
  by_contra! hkd
  have ht := mul_pos hA hB
  have hm := h _ ht.le
  rw [inv_mul_le_iff₀ hA, ← mul_assoc] at hm
  have hl := (pow_le_pow_right₀ (le_add_of_nonneg_left ht.le : 1 ≤ A*B+1) hkd).trans hm
  rw [pow_succ, mul_comm] at hl
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (lt_add_one (A*B))
    (pow_pos (add_pos ht one_pos) k))) hl

end KAWA
