module

import LeanGeometry.Geometry.Complex.OrbitMomentInvariance
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open scoped ContDiff Classical

example {H : Type*} [Group H] [Fintype H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ)) :
    let F := fun (x : Fin n → ℂ) (a : H ⊕ H → Option (Fin n)) ↦
      ∑ g : H, ∏ i, (a i).elim 1 (ρ g x)
    ContDiff ℝ ∞ F ∧ ∀ (g : H) x, F (ρ g x) = F x := by
  obtain ⟨hf, hi⟩ := contDiff_and_invariant_sum_prod_coordinates (I := H ⊕ H) ρ
  exact ⟨(hf.restrict_scalars ℝ).of_le (by simp), hi⟩

assert_no_sorry contDiff_and_invariant_sum_prod_coordinates

end LeanGeometry
