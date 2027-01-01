module

import LeanGeometry.LinearAlgebra.SubsetPowerExpansion
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open scoped Classical
assert_no_sorry sum_pow_card_eq_sum_prod_ite_mem

example {I A : Type*} [Fintype I] [DecidableEq I] [CommRing A] (x : I → A) (w : Finset I → A) :
    (∑ s : Finset I, w s * (∑ j ∈ s, x j) ^ Fintype.card I) =
      ∑ f : I → I, (∑ s : Finset I, if ∀ i, f i ∈ s then w s else 0) * ∏ i, x (f i) := by
  simp only [sum_pow_card_eq_sum_prod_ite_mem, Finset.mul_sum, Finset.sum_mul,
    mul_ite, ite_mul, mul_zero, zero_mul]
  exact Finset.sum_comm

end LeanGeometry
