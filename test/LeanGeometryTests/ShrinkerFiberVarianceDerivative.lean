module

import LeanGeometry.Geometry.Kahler.FiberVarianceDerivative
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Matrix
open scoped ContDiff

variable {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
local notation "V" => (Fin n → ℂ)

example (hf : ContDiffAt ℝ ∞ f z) (v : V) :
    ContDiffAt ℝ ∞ (barCoeffs f) z ∧
    star v ⬝ᵥ barCoeffs f z = wirtingerBar f z v ∧
    (barCoeffs f z = 0 ↔ DifferentiableAt ℂ f z) :=
  ⟨barCoeffs_smooth hf, barCoeffs_dotProduct f z v,
    barCoeffs_eq_zero_iff (hf.differentiableAt (by simp))⟩

example (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (c : ℂ) :
    barCoeffs (c • f + g) z = c • barCoeffs f z + barCoeffs g z := by
  rw [barCoeffs_add (hf.const_smul c) hg, barCoeffs_smul hf]

example {P : V → V} (hf : DifferentiableAt ℝ f (P z)) (hp : DifferentiableAt ℂ P z) :
    barCoeffs (f ∘ P) z =
      (LinearMap.toMatrix' (fderiv ℂ P z).toLinearMap)ᴴ *ᵥ barCoeffs f (P z) :=
  barCoeffs_comp hf hp

assert_no_sorry LeanGeometry.Kahler.barCoeffs
assert_no_sorry LeanGeometry.Kahler.barCoeffs_dotProduct
assert_no_sorry LeanGeometry.Kahler.barCoeffs_comp
assert_no_sorry LeanGeometry.Kahler.barCoeffs_eq_zero_iff
assert_no_sorry LeanGeometry.Kahler.barCoeffs_add
assert_no_sorry LeanGeometry.Kahler.barCoeffs_smul
assert_no_sorry LeanGeometry.Kahler.barCoeffs_smooth
