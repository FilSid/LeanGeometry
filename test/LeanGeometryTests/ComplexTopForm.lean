module

import LeanGeometry.Bridges.Kahler.ComplexTopForm
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler

variable {m : ℕ}
local notation "V" => (Fin (m + 1) → ℂ)

example (A : V [⋀^Fin (2 + 2 * m)]→L[ℝ] ℂ) (L : V ≃L[ℂ] V) (v : Fin (2 + 2 * m) → V) :
    |LinearMap.det (L.restrictScalars ℝ : V →ₗ[ℝ] V)|⁻¹ • A v = A (L.symm ∘ v) := by
  rw [← abs_inv]
  exact abs_inv_det_smul_topForm (by omega) A L v

assert_no_sorry LeanGeometry.Kahler.det_restrictScalars_eq_normSq_det
assert_no_sorry LeanGeometry.Kahler.topForm_comp_complexLinearEquiv
assert_no_sorry LeanGeometry.Kahler.abs_inv_det_smul_topForm
