module

import LeanGeometry.Geometry.Kahler.ReflectionAdjugateDivergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Util.AssertNoSorry

open LeanGeometry Complex MeasureTheory

variable {m : ℕ} {H : Type*} [Group H]
    {ρ : ContRepresentation ℂ H (Fin m → ℂ)} {D : Submodule ℂ (Fin m → ℂ)}
    (B : ReflectionCoordinates ρ D)

local notation "V" => (Fin m → ℂ)

example (c : ℂ) (u : V) {g : V → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    Integrable (fun z ↦ fderiv ℝ g z (c • B.normalAdjugate z u)) ∧
    (∫ z, fderiv ℝ g z (c • B.normalAdjugate z u)) = 0 :=
  B.integrable_and_integral_fderiv_smul_normalAdjugate_eq_zero volume c u hg hc

example (u : V) : ∀ g : V → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
    (∫ z, fderiv ℝ g z (B.normalAdjugate z u)) = 0 :=
  fun _ ↦ B.integral_fderiv_normalAdjugate_eq_zero volume u

example (u : V) : ∀ g : V → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
    (∫ z, fderiv ℝ g z (I • B.normalAdjugate z u)) = 0 :=
  fun _ ↦ B.integral_fderiv_I_smul_normalAdjugate_eq_zero volume u

open LeanGeometry.ReflectionCoordinates in
assert_no_sorry integrable_and_integral_fderiv_smul_normalAdjugate_eq_zero
assert_no_sorry LeanGeometry.ReflectionCoordinates.integral_fderiv_normalAdjugate_eq_zero
assert_no_sorry LeanGeometry.ReflectionCoordinates.integral_fderiv_I_smul_normalAdjugate_eq_zero
