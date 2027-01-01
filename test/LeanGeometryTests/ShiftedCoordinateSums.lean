module

import LeanGeometry.Geometry.Complex.ShiftedCoordinateSums
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

variable {I H : Type*} [Fintype I] [Fintype H] {n : ℕ} {u v : H → Fin n → ℂ}

example (h : ∀ a : H ⊕ H → Option (Fin n),
    (∑ j, ∏ i, (a i).elim 1 (u j)) = ∑ j, ∏ i, (a i).elim 1 (v j))
    (a c : H → Fin n) (b d : H → ℂ) :
    (∑ j, (∏ i, (u j (a i) - b i)) * ∏ i, (u j (c i) - d i)) =
      ∑ j, (∏ i, (v j (a i) - b i)) * ∏ i, (v j (c i) - d i) := by
  have he := sum_prod_sub_eq_of_sum_prod_option_eq h
    (fun i ↦ some (Sum.elim a c i)) (Sum.elim b d)
  simp only [Fintype.prod_sum_type] at he
  exact he

assert_no_sorry sum_prod_sub_eq_of_sum_prod_option_eq

end LeanGeometry
