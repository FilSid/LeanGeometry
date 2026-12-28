module

import LeanGeometry.Geometry.Kahler.HamiltonLocal
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Complex Filter
open scoped ContDiff Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

-- A nonzero holomorphic correction is allowed. In the application it
-- is minus the trace of the complex Jacobian of the gradient.
example {p q : V → ℝ} {A : V → V} {J : V → ℂ} {z : V}
    (hp : ContDiffAt ℝ 2 p z) (hq : DifferentiableAt ℝ q z)
    (ha : DifferentiableAt ℂ A z) (hj : DifferentiableAt ℂ J z)
    (hi : ∀ᶠ y in 𝓝 z, fderiv ℝ p y (I • A y) = 2 * (J y).im)
    (hb : ∀ v, localDDC p z ![A z, I • v] = fderiv ℝ q z v) :
    fderiv ℝ (fun y ↦ fderiv ℝ p y (A y) + 2 * (J y).re - 2 * q y) z = 0 :=
  (hasFDerivAt_zero_of_rotated_identity hp hq ha hj hi hb).fderiv

assert_no_sorry LeanGeometry.Kahler.hasFDerivAt_zero_iff_of_rotated_identity
assert_no_sorry LeanGeometry.Kahler.hasFDerivAt_zero_of_rotated_identity
