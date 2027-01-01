module

import LeanGeometry.LinearAlgebra.SurjectiveProducts
import Mathlib.Basic.Complex.Basic
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

assert_no_sorry exists_pos_sum_prod_surjective_eq_nsmul

example : ∃ c : ℕ, 0 < c ∧ ∀ x : I → ℂ,
    (c : ℂ)⁻¹ * (∑ f : I → I, if Function.Surjective f then ∏ i, x (f i) else 0) =
      ∏ i, x i := by
  obtain ⟨c, hc, he⟩ := exists_pos_sum_prod_surjective_eq_nsmul (I := I) (A := ℂ)
  refine ⟨c, hc, fun x ↦ ?_⟩
  rw [he x, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hc.ne')]

end LeanGeometry
