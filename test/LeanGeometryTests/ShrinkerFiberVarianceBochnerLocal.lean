module

import LeanGeometry.Geometry.Kahler.FiberVarianceBochnerLocal
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Matrix
open scoped ContDiff

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

example {L : V → ℝ} {Z : V → V} {z : V}
    (hL : ContDiffAt ℝ 2 L z) (hZ : ContDiffAt ℝ 2 Z z) :
    fiberDivergence L (barAcceleration Z) z =
      star (Z z) ⬝ᵥ barCoeffs (fiberDivergence L Z) z -
      star (Z z) ⬝ᵥ (leviMatrix (fderiv ℝ (fderiv ℝ L) z) *ᵥ Z z) +
      (barJacobian Z z * (barJacobian Z z)ᵀᴴ).trace :=
  fiberDivergence_barAcceleration hL hZ

assert_no_sorry LeanGeometry.Kahler.fiberDivergence_barAcceleration
