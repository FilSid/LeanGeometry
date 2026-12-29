module

import LeanGeometry.Geometry.Kahler.FiberVarianceCommutator
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Matrix
open scoped ContDiff

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

example {L : V → ℝ} {Z : V → V} {z : V}
    (hL : ContDiffAt ℝ 2 L z) (hZ : ContDiffAt ℝ 2 Z z) (j : Fin n) :
    wirtingerBar (fiberDivergence L Z) z (Pi.single j 1) =
      fiberDivergence L (fun y ↦ wirtingerBar Z y (Pi.single j 1)) z +
      (leviMatrix (fderiv ℝ (fderiv ℝ L) z) *ᵥ Z z) j :=
  wirtingerBar_fiberDivergence hL hZ j

assert_no_sorry LeanGeometry.Kahler.wirtingerBar_fiberDivergence
