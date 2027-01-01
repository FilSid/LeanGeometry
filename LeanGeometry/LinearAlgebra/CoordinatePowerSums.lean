module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

/-! # Coordinate power sums as sums of products -/

public section
namespace LeanGeometry

/-- A coordinate power sum of degree at most the size of the family is one
sum of coordinate products. The unused factors are all equal to one. -/
theorem exists_sum_prod_option_eq_sum_pow {H A : Type*} [Fintype H] [DecidableEq H]
    [CommSemiring A] {n : ℕ} (v : H → Fin n → A) (j : Fin n) (k : ℕ)
    (hk : k ≤ Fintype.card H) :
    ∃ a : H ⊕ H → Option (Fin n),
      (∑ g : H, ∏ i, (a i).elim 1 (v g)) = ∑ g : H, (v g j) ^ k := by
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq
    (show k ≤ (Finset.univ : Finset H).card by rwa [Finset.card_univ])
  let b := fun i : H ↦ if i ∈ s then some j else none
  refine ⟨Sum.elim b (fun _ ↦ none), Finset.sum_congr rfl fun g _ ↦ ?_⟩
  rw [Fintype.prod_sum_type]
  change (∏ i, (b i).elim 1 (v g)) * (∏ _ : H, (1 : A)) = _
  have h : (∏ i, (b i).elim 1 (v g)) = ∏ _ ∈ s, v g j := by
    rw [← Fintype.prod_ite_mem s (fun _ ↦ v g j)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ s <;> simp [b, hi]
  rw [h, Finset.prod_const_one, mul_one, Finset.prod_const, hs]

end LeanGeometry
