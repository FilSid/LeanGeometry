module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! # Sums of products of shifted coordinates -/

public section
namespace LeanGeometry

variable {I H : Type*} [Fintype I] [Fintype H] {n : ℕ} {u v : H → Fin n → ℂ}

/-- If two families have equal sums of coordinate products with the constant
one allowed in each slot, the sums remain equal after independent shifts. -/
theorem sum_prod_sub_eq_of_sum_prod_option_eq
    (h : ∀ a : I → Option (Fin n),
      (∑ j, ∏ i, (a i).elim 1 (u j)) = ∑ j, ∏ i, (a i).elim 1 (v j))
    (a : I → Option (Fin n)) (b : I → ℂ) :
    (∑ j, ∏ i, ((a i).elim 1 (u j) - b i)) = ∑ j, ∏ i, ((a i).elim 1 (v j) - b i) := by
  classical
  have hs (s : Finset I) :
      (∑ j, ∏ i ∈ s, (a i).elim 1 (u j)) = ∑ j, ∏ i ∈ s, (a i).elim 1 (v j) := by
    have he (x : Fin n → ℂ) :
        (∏ i, (if i ∈ s then a i else none).elim 1 x) = ∏ i ∈ s, (a i).elim 1 x := by
      rw [← Fintype.prod_ite_mem s (fun i ↦ (a i).elim 1 x)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ s <;> simp [hi]
    simpa only [he] using h (fun i ↦ if i ∈ s then a i else none)
  simp only [sub_eq_add_neg, Fintype.prod_add]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, hs s]

end LeanGeometry
