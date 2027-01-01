module

import LeanGeometry.Geometry.Complex.IntegralPolynomialImage
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open MvPolynomial

variable {I J : Type*} [Finite I]
assert_no_sorry range_aeval_eq_zeroLocus_ker_of_isIntegral

example (p : MvPolynomial I ℂ) (y : Option I → ℂ) :
    let P : Option I → MvPolynomial I ℂ := fun j ↦ j.elim p X
    y ∈ zeroLocus ℂ (RingHom.ker (aeval (R := ℂ) P)) → y none = aeval (y ∘ some) p := by
  intro P hy
  have hi : (aeval (R := ℂ) P).toRingHom.IsIntegral := by
    apply RingHom.isIntegral_of_surjective
    intro q
    refine ⟨rename some q, ?_⟩
    change aeval P (rename some q) = q
    rw [aeval_rename]
    exact aeval_X_left_apply q
  rw [← range_aeval_eq_zeroLocus_ker_of_isIntegral P hi] at hy
  obtain ⟨x, rfl⟩ := hy
  have he : (fun j ↦ aeval x (P j)) ∘ some = x := funext fun i ↦ aeval_X x i
  rw [he]
  rfl

end LeanGeometry
