module

import LeanGeometry.Geometry.Complex.OrbitMomentPolynomial
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open MvPolynomial

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ))

example (g : H) (j : Fin n) (z : Fin n → ℂ) :
    aeval z (orbitLinearCoord ρ g j) = ρ g z j :=
  aeval_orbitLinearCoord ρ g j z

example (j : Fin n) : orbitLinearCoord ρ 1 j = X j :=
  orbitLinearCoord_one ρ j

-- The polynomial coordinates distinguish precisely the distinct orbits.
example (x y : Fin n → ℂ) :
    (∀ a, aeval x (orbitMomentPolynomial ρ a) = aeval y (orbitMomentPolynomial ρ a)) ↔
      ∃ g : H, ρ g x = y := by
  simp only [aeval_orbitMomentPolynomial, ← funext_iff, orbitMoments_eq_iff]

assert_no_sorry orbitLinearCoord
assert_no_sorry aeval_orbitLinearCoord
assert_no_sorry orbitLinearCoord_one
assert_no_sorry orbitMomentPolynomial
assert_no_sorry aeval_orbitMomentPolynomial

end LeanGeometry
