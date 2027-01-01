module

import LeanGeometry.Geometry.Complex.OrbitMomentKernel
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

example {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ)) (v : Fin n → ℂ) :
    fderiv ℂ (orbitMoments ρ) 0 v = 0 ↔ ∑ g : H, ρ g v = 0 :=
  fderiv_orbitMoments_eq_zero_iff ρ 0 v Finset.univ (by simp)

assert_no_sorry fderiv_orbitMoments_eq_zero_iff
assert_no_sorry eq_zero_of_fderiv_orbitMoments_eq_zero_of_fixed
assert_no_sorry exists_leftInverse_orbitMoments_subtype

end LeanGeometry
