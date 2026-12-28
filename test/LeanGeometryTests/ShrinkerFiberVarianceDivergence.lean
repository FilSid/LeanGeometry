module

import LeanGeometry.Geometry.Kahler.FiberVarianceDivergence
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Matrix Complex
open scoped ComplexConjugate

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

example (L : V → ℝ) (Z : V → V) (z : V) :
    2 * (fiberDivergence L Z z).re =
      LinearMap.trace ℝ V (fderiv ℝ Z z).toLinearMap + fderiv ℝ L z (Z z) :=
  two_mul_fiberDivergence_re L Z z

example (L : V → ℝ) {Z W : V → V} {z : V}
    (hZ : DifferentiableAt ℝ Z z) (hW : DifferentiableAt ℝ W z) :
    fiberDivergence L (Z + W) z = fiberDivergence L Z z + fiberDivergence L W z :=
  fiberDivergence_add L hZ hW

example (L : V → ℝ) {Z : V → V} {z : V}
    (hZ : DifferentiableAt ℝ Z z) (c : ℂ) :
    fiberDivergence L (c • Z) z = c * fiberDivergence L Z z :=
  fiberDivergence_smul L hZ c

example (L : V → ℝ) {u : V → ℂ} {Z : V → V} {z : V}
    (hu : DifferentiableAt ℝ u z) (hZ : DifferentiableAt ℝ Z z) :
    fiberDivergence L (fun y ↦ conj (u y) • Z y) z =
      conj (u z) * fiberDivergence L Z z + star (barCoeffs u z) ⬝ᵥ Z z :=
  fiberDivergence_conj_smul L hu hZ

example {L H : V → ℝ} {Z : V → V} {z : V}
    (hL : DifferentiableAt ℝ L z) (hH : DifferentiableAt ℝ H z)
    (hZ : DifferentiableAt ℝ Z z) :
    let D (y : V) := Real.exp (L y - H y)
    LinearMap.trace ℝ V (fderiv ℝ (D • Z) z).toLinearMap + fderiv ℝ H z (D z • Z z) =
      D z * (2 * (fiberDivergence L Z z).re) :=
  scaled_fiberDivergence_real hL hH hZ

assert_no_sorry LeanGeometry.Kahler.fiberDivergence
assert_no_sorry LeanGeometry.Kahler.two_mul_fiberDivergence_re
assert_no_sorry LeanGeometry.Kahler.fiberDivergence_add
assert_no_sorry LeanGeometry.Kahler.fiberDivergence_smul
assert_no_sorry LeanGeometry.Kahler.fiberDivergence_conj_smul
assert_no_sorry LeanGeometry.Kahler.scaled_fiberDivergence_real
