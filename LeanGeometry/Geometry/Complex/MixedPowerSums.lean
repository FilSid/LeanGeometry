module

public import LeanGeometry.Geometry.Complex.HigherPowerSums
public import LeanGeometry.LinearAlgebra.SubsetPowerSums
import LeanGeometry.LinearAlgebra.SurjectionIndicator
import LeanGeometry.LinearAlgebra.SubsetPowerExpansion
import LeanGeometry.LinearAlgebra.SurjectiveProducts
import Mathlib.Data.Fintype.BigOperators

/-! # Polarization of the higher power sums -/

public section
namespace LeanGeometry

open scoped Classical

/-- Finite differences extract the product of all the entries. The
positive integer is the number of permutations of the index set. -/
theorem exists_pos_nsmul_prod_eq_sum_pow {I A : Type*} [Fintype I] [DecidableEq I]
    [CommRing A] :
    ∃ c : ℕ, 0 < c ∧ ∀ x : I → A, c • (∏ i, x i) =
      ∑ s : Finset I, (-1 : A) ^ sᶜ.card * (∑ j ∈ s, x j) ^ Fintype.card I := by
  obtain ⟨c, hc, he⟩ := exists_pos_sum_prod_surjective_eq_nsmul (I := I) (A := A)
  refine ⟨c, hc, fun x ↦ ?_⟩
  simp only [← he, sum_pow_card_eq_sum_prod_ite_mem, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have h := sum_neg_one_pow_card_compl_eq_ite_surjective (A := A) f
  have h' := congrArg (· * (∏ i, x (f i))) h
  rw [Finset.sum_mul] at h'
  simpa only [ite_mul, mul_ite, zero_mul, mul_zero, one_mul] using h'.symm

/-- In a complex algebra, mixed sums of order at most the number of
points generate all mixed sums, including those with repeated indices. -/
theorem sum_prod_mem_of_bounded_mixed_sums {H A I : Type*} [Fintype H] [Fintype I]
    [CommRing A] [Algebra ℂ A] (S : Subalgebra ℂ A) (v : H → I → A)
    (hp : ∀ k : ℕ, k ≤ Fintype.card H → ∀ a : Fin k → I, (∑ g, ∏ i, v g (a i)) ∈ S) :
    (∑ g : H, ∏ i, v g i) ∈ S := by
  obtain ⟨c, hc, he⟩ := exists_pos_nsmul_prod_eq_sum_pow (I := I) (A := A)
  apply (S.toSubmodule.smul_mem_iff (Nat.cast_ne_zero.mpr hc.ne' : (c : ℂ) ≠ 0)).mp
  rw [Nat.cast_smul_eq_nsmul, Finset.smul_sum]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine S.sum_mem fun s _ ↦ ?_
  rw [← Finset.mul_sum]
  exact S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _)
    (sum_pow_mem_of_sum_pow_mem_le_card S (fun g ↦ ∑ i ∈ s, v g i)
      (sum_pow_sum_mem_of_sum_prod_mem S v hp s) _)

end LeanGeometry
