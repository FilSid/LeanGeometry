module

public import LeanGeometry.Geometry.Complex.ElementarySymmetricPowerSums

/-! # Higher power sums in a complex subalgebra -/

namespace LeanGeometry

/-- For a family of `N` entries, a complex subalgebra containing the power sums
through degree `N` contains every power sum. -/
public theorem sum_pow_mem_of_sum_pow_mem_le_card {H A : Type*}
    [Fintype H] [CommRing A] [Algebra ℂ A] (S : Subalgebra ℂ A) (f : H → A)
    (hp : ∀ k : ℕ, k ≤ Fintype.card H → (∑ g, f g ^ k) ∈ S) :
    ∀ k : ℕ, (∑ g, f g ^ k) ∈ S := by
  have hz (k : ℕ) (hk : Fintype.card H < k) : MvPolynomial.esymm H ℂ k = 0 := by
    have h : (Finset.univ : Finset H).card < k := by rwa [Finset.card_univ]
    rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr h, Finset.sum_empty]
  have he (k : ℕ) : MvPolynomial.aeval f (MvPolynomial.esymm H ℂ k) ∈ S := by
    rcases le_or_gt k (Fintype.card H) with hk | hk
    · exact aeval_esymm_mem_of_sum_pow_mem S f hp k hk
    rw [hz k hk, map_zero]
    exact S.zero_mem
  have hsum (k : ℕ) : MvPolynomial.aeval f (MvPolynomial.psum H ℂ k) = ∑ g, f g ^ k := by
    simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
  intro k
  induction k using Nat.strong_induction_on with | ind k ih
  rcases le_or_gt k (Fintype.card H) with hk | hk
  · exact hp k hk
  have hk' : 0 < k := (Nat.zero_le _).trans_lt hk
  rw [← hsum k, MvPolynomial.psum_eq_mul_esymm_sub_sum H ℂ k hk', hz k hk, mul_zero,
    zero_sub, map_neg, map_sum]
  refine S.neg_mem (S.sum_mem fun a ha ↦ ?_)
  obtain ⟨ha, hi⟩ := Finset.mem_filter.mp ha
  have hlt : a.2 < k := by
    rw [← Finset.mem_antidiagonal.mp ha]
    exact Nat.lt_add_of_pos_left (Set.mem_Ioo.mp hi).1
  rw [map_mul, map_mul, map_pow, map_neg, map_one, hsum]
  exact S.mul_mem (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) (he a.1)) (ih a.2 hlt)

end LeanGeometry
