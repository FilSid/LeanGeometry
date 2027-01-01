module

import LeanGeometry.LinearAlgebra.SubsetPowerSums
import LeanGeometry.Geometry.Complex.ElementarySymmetricPowerSums
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

variable {H A I : Type*} [Fintype H] [Fintype I] [DecidableEq I]
    [CommRing A] [Algebra ℂ A] (S : Subalgebra ℂ A) (v : H → I → A)
    (hp : ∀ k : ℕ, k ≤ Fintype.card H → ∀ a : Fin k → I, (∑ g, ∏ i, v g (a i)) ∈ S)

include hp

example (s : Finset I) :
    ∀ k : ℕ, k ≤ Fintype.card H → (∑ g, (∑ i ∈ s, v g i) ^ k) ∈ S :=
  sum_pow_sum_mem_of_sum_prod_mem S v hp s

-- The degree-zero expansion includes the unique empty tuple.
example : (∑ g, (∑ i ∈ (∅ : Finset I), v g i) ^ 0) ∈ S :=
  sum_pow_sum_mem_of_sum_prod_mem S v hp ∅ 0 (Nat.zero_le _)

-- Newton's identities now apply to every partial coordinate sum.
example (s : Finset I) :
    ∀ k : ℕ, k ≤ Fintype.card H →
      MvPolynomial.aeval (fun g ↦ ∑ i ∈ s, v g i) (MvPolynomial.esymm H ℂ k) ∈ S :=
  aeval_esymm_mem_of_sum_pow_mem S (fun g ↦ ∑ i ∈ s, v g i)
    (sum_pow_sum_mem_of_sum_prod_mem S v hp s)

assert_no_sorry sum_pow_sum_mem_of_sum_prod_mem

end LeanGeometry
