module

import LeanGeometry.Geometry.Complex.OrbitSeparator
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open scoped ContDiff

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ))

local notation "E" => (Fin n → ℂ)
assert_no_sorry exists_orbit_separator_sq_mul_coord

example (x : E) (j : Fin n) :
    ∃ (P : E → ℂ) (a : H ⊕ H → Option (Fin n)) (b : H ⊕ H → ℂ),
      ContDiff ℂ ω P ∧ P x ≠ 0 ∧ (∀ g : H, ρ g x ≠ x → P (ρ g x) = 0) ∧
      ∀ z : E, (∑ g : H, P (ρ g z) ^ 2 * (ρ g z j - x j)) =
        ∑ g : H, ∏ i, ((a i).elim 1 (ρ g z) - b i) := by
  obtain ⟨P, hd, hx, hz, hp⟩ := exists_orbit_separator_sq_mul_coord ρ x
  obtain ⟨a, b, he⟩ := hp j
  exact ⟨P, a, b, hd, hx, hz, fun z ↦ Finset.sum_congr rfl fun g _ ↦ he (ρ g z)⟩

end LeanGeometry
