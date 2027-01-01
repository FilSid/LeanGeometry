module

import LeanGeometry.Analysis.SquaredWeightDerivative
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

variable {n : ℕ}
local notation "E" => (Fin n → ℂ)
assert_no_sorry fderiv_sq_mul_coord_sub_of_fixed
assert_no_sorry fderiv_sq_mul_coord_sub_of_zero

open scoped Classical in
example {H : Type*} [Fintype H] (A : H → E →L[ℂ] E) (P : E → ℂ)
    (x v : E) (j : Fin n) (hP : Differentiable ℂ P)
    (hz : ∀ h, A h x ≠ x → P (A h x) = 0) :
    (∑ h, fderiv ℂ (fun z ↦ P (A h z) ^ 2 * (A h z j - x j)) x v) =
      ∑ h, if A h x = x then P x ^ 2 * A h v j else 0 := by
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  split
  next ha => exact fderiv_sq_mul_coord_sub_of_fixed (A h) P x v j (hP _) ha
  next ha => exact fderiv_sq_mul_coord_sub_of_zero (A h) P x v j (hP _) (hz h ha)

end LeanGeometry
