module

import LeanGeometry.LinearAlgebra.DiracExteriorDerivative
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Exterior
open scoped Matrix.Norms.Elementwise ContDiff

variable {n : ℕ}

example (n : ℕ) : ContDiff ℂ ω (lift (n := n)) := contDiff_lift_complex n
example (n : ℕ) : ContDiff ℝ ∞ (lift (n := n)) := contDiff_lift n

example (A B : M n) :
    fderiv ℂ lift A B = ∑ i, ∑ j, B i j • (create i * lift A * annihilate j) :=
  fderiv_lift_complex A B

example (A B : M n) :
    fderiv ℝ lift A B = ∑ i, ∑ j, B i j • (create i * lift A * annihilate j) :=
  fderiv_lift A B

example (A B : M n) : fderiv ℝ lift A (A * B) = lift A * infinitesimal B :=
  fderiv_lift_mul A B

example {A : M n} (hA : IsUnit A) (B : M n) :
    fderiv ℝ lift A B = lift A * infinitesimal (A⁻¹ * B) := fderiv_lift_of_isUnit hA B

assert_no_sorry contDiff_lift_complex
assert_no_sorry contDiff_lift
assert_no_sorry fderiv_lift_complex
assert_no_sorry fderiv_lift
assert_no_sorry fderiv_lift_mul
assert_no_sorry fderiv_lift_of_isUnit
