module

import LeanGeometry.Geometry.Complex.IntegralOfSymmetric
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

assert_no_sorry isIntegral_of_aeval_esymm_mem

example {H : Type*} [Fintype H] {n : ℕ} (f : H → MvPolynomial (Fin n) ℂ) :
    let c := fun k : Fin (Fintype.card H + 1) ↦ MvPolynomial.aeval f (MvPolynomial.esymm H ℂ k.val)
    ∀ i, IsIntegral (Algebra.adjoin ℂ (Set.range c)) (f i) := by
  intro c
  refine isIntegral_of_aeval_esymm_mem _ f fun k hk ↦ Algebra.subset_adjoin ?_
  exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩

end LeanGeometry
