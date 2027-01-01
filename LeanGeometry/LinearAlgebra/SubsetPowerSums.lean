module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Power sums of partial coordinate sums -/

public section
namespace LeanGeometry

/-- Mixed sums through the cardinality of the family suffice for the power
sums of any partial coordinate sum through the same degree. -/
theorem sum_pow_sum_mem_of_sum_prod_mem {H A I : Type*} [Fintype H]
    [CommRing A] [Algebra ℂ A] (S : Subalgebra ℂ A) (v : H → I → A)
    (hp : ∀ k : ℕ, k ≤ Fintype.card H → ∀ a : Fin k → I, (∑ g, ∏ i, v g (a i)) ∈ S)
    (s : Finset I) :
    ∀ k : ℕ, k ≤ Fintype.card H → (∑ g, (∑ i ∈ s, v g i) ^ k) ∈ S := by
  intro k hk
  have he (g : H) : (∑ i ∈ s, v g i) ^ k =
      ∑ a : Fin k → s, ∏ i, v g (a i).val := by
    simpa only [Finset.sum_coe_sort, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      using Fintype.prod_sum (κ := fun _ : Fin k ↦ ↥s) (fun _ i ↦ v g i.val)
  simp_rw [he]
  rw [Finset.sum_comm]
  exact S.sum_mem fun a _ ↦ hp k hk (fun i ↦ (a i).val)

end LeanGeometry
