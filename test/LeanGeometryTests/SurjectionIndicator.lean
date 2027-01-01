module

import LeanGeometry.LinearAlgebra.SurjectionIndicator
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open scoped Classical

variable {I A : Type*} [Fintype I] [DecidableEq I] [CommRing A]
/-! ## Tests -/

example (f : I → I) (c : A) :
    (∑ s : Finset I, if ∀ i, f i ∈ s then (-1 : A) ^ sᶜ.card * c else 0) =
      if Function.Surjective f then c else 0 := by
  simpa only [Finset.sum_mul, ite_mul, zero_mul, one_mul] using
    congrArg (· * c) (sum_neg_one_pow_card_compl_eq_ite_surjective (A := A) f)

assert_no_sorry sum_neg_one_pow_card_compl_eq_ite_surjective

end LeanGeometry
