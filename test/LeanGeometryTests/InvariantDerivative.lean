module

import LeanGeometry.Analysis.InvariantDerivative
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

variable {H E Y : Type*} [Group H] [Fintype H] [DecidableEq H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ρ : ContRepresentation ℂ H E) {F : E → Y} {x v : E}

example (hF : DifferentiableAt ℂ F x) (hi : ∀ g z, F (ρ g z) = F z)
    (S : Finset H) (hS : ∀ g, g ∈ S ↔ ρ g x = x)
    (hv : ∑ g ∈ S, ρ g v = 0) :
    fderiv ℂ F x v = 0 :=
  fderiv_eq_zero_of_stabilizer_sum_eq_zero ρ hF hi S hS hv

-- At the origin the sum runs over the entire group.
example (hF : DifferentiableAt ℂ F 0) (hi : ∀ g z, F (ρ g z) = F z)
    (hv : ∑ g : H, ρ g v = 0) :
    fderiv ℂ F 0 v = 0 :=
  fderiv_eq_zero_of_stabilizer_sum_eq_zero ρ hF hi Finset.univ (by simp) hv

assert_no_sorry fderiv_eq_zero_of_stabilizer_sum_eq_zero

end LeanGeometry
