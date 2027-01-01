module

import LeanGeometry.LinearAlgebra.CoordinatePowerSums
import LeanGeometry.Geometry.Complex.OrbitMoments
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

-- Applying the theorem in a function algebra gives one coordinate of the
-- actual orbit moment map that works at every point of the representation.
example {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ)) (j : Fin n) (k : ℕ)
    (hk : k ≤ Fintype.card H) :
    ∃ a : H ⊕ H → Option (Fin n), ∀ z : Fin n → ℂ,
      orbitMoments ρ z a = ∑ g : H, (ρ g z j) ^ k := by
  let v := fun (g : H) (i : Fin n) (z : Fin n → ℂ) ↦ ρ g z i
  obtain ⟨a, ha⟩ := exists_sum_prod_option_eq_sum_pow v j k hk
  refine ⟨a, fun z ↦ ?_⟩
  have he (g : H) (i : H ⊕ H) : ((a i).elim 1 (v g)) z = (a i).elim 1 (ρ g z) := by
    cases a i <;> rfl
  simpa only [Finset.sum_apply, Finset.prod_apply, Pi.pow_apply, he, orbitMoments] using
    congrFun ha z

assert_no_sorry exists_sum_prod_option_eq_sum_pow

end LeanGeometry
