module

import LeanGeometry.Geometry.Complex.ShiftedCoordinateProduct
import Mathlib.Data.Fintype.Sum
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

assert_no_sorry exists_prod_shifted_coord_ne_zero

example {H : Type*} [Fintype H] {n : ℕ}
    (x : Fin n → ℂ) (u v : H → Fin n → ℂ) (hv : ∀ h, v h ≠ x) :
    ∃ (a : H ⊕ H → Option (Fin n)) (b : H ⊕ H → ℂ),
      let P := fun y : Fin n → ℂ ↦ ∏ i, ((a i).elim 1 y - b i)
      P x ≠ 0 ∧ (∀ h, u h ≠ x → P (u h) = 0) ∧ ∀ h, P (v h) = 0 := by
  obtain ⟨a, b, hx, h⟩ := exists_prod_shifted_coord_ne_zero x (Sum.elim u v)
  exact ⟨a, b, hx, fun i ↦ h (.inl i), fun i ↦ h (.inr i) (hv i)⟩

end LeanGeometry
