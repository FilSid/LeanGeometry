module

import LeanGeometry.Geometry.Complex.ElementarySymmetricReciprocal
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

/-! ## Tests -/

example {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
    (v : H → ℂ) (hv : ∀ g, v g ≠ 0) :
    (∑ g, (v g)⁻¹) =
      MvPolynomial.aeval v (MvPolynomial.esymm H ℂ (Fintype.card H - 1)) / (∏ g, v g) := by
  have hp : (∏ g, v g) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ ↦ hv g
  rw [aeval_esymm_card_sub_one v hv, mul_div_cancel_left₀ _ hp]

example (z : ℂ) (hz : z ≠ 0) :
    MvPolynomial.aeval (fun _ : Unit ↦ z)
      (MvPolynomial.esymm Unit ℂ (Fintype.card Unit - 1)) = z * z⁻¹ := by
  simpa only [Fintype.prod_unique, Fintype.sum_unique] using
    aeval_esymm_card_sub_one (fun _ : Unit ↦ z) (fun _ ↦ hz)

assert_no_sorry aeval_esymm_card_sub_one

end LeanGeometry
