module

import LeanGeometry.Geometry.Complex.ElementarySymmetricPowerSums
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

variable {H A : Type*} [Fintype H] [CommRing A] [Algebra ℂ A]

example (S : Subalgebra ℂ A) (f : H → A)
    (hp : ∀ k : ℕ, k ≤ Fintype.card H → ∑ g, f g ^ k ∈ S) : ∏ g, f g ∈ S := by
  have h := aeval_esymm_mem_of_sum_pow_mem S f hp _ le_rfl
  have hu : Finset.powersetCard (Fintype.card H) (Finset.univ : Finset H) = {Finset.univ} :=
    Finset.powersetCard_self _
  simpa only [MvPolynomial.esymm, hu, Finset.sum_singleton, map_prod, MvPolynomial.aeval_X] using h

assert_no_sorry aeval_esymm_mem_of_sum_pow_mem

end LeanGeometry
