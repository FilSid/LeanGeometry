module

import LeanGeometry.Geometry.Complex.MixedPowerSums
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

example {H A : Type*} [Fintype H] [CommRing A] [Algebra ℂ A] (S : Subalgebra ℂ A)
    {m : ℕ} (v : H → Fin m → A)
    (hp : ∀ k : ℕ, k ≤ Fintype.card H → ∀ a : Fin k → Fin m, (∑ g, ∏ i, v g (a i)) ∈ S)
    (d : ℕ) (j : Fin d → Fin m) :
    (∑ g, ∏ i, v g (j i)) ∈ S :=
  sum_prod_mem_of_bounded_mixed_sums S (fun g i ↦ v g (j i))
    (fun k hk a ↦ hp k hk (j ∘ a))

assert_no_sorry exists_pos_nsmul_prod_eq_sum_pow
assert_no_sorry sum_prod_mem_of_bounded_mixed_sums

end LeanGeometry
