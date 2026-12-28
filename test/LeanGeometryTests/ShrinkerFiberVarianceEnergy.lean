module

import LeanGeometry.Geometry.Kahler.FiberVarianceEnergy
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Matrix
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

example (hw : IsPositiveForm w) (u : FunC) (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hx : e.val.symm z ∈ q.val.source) :
    let J := LinearMap.toMatrix' (fderiv ℂ (q.val ∘ e.val.symm) z).toLinearMap
    ContDiffAt ℝ ∞ (u ∘ e.val.symm) z ∧
    ContDiffAt ℝ ∞ (hw.chartBarGradient u e) z ∧
    barCoeffs (u ∘ e.val.symm) z =
      Jᴴ *ᵥ barCoeffs (u ∘ q.val.symm) (q.val (e.val.symm z)) ∧
    fderiv ℂ (q.val ∘ e.val.symm) z (hw.chartBarGradient u e z) =
      hw.chartBarGradient u q (q.val (e.val.symm z)) :=
  ⟨smooth_complex_in_chart u e hz, hw.chartBarGradient_smooth u e hz,
    barCoeffs_change u e q hz hx, hw.chartBarGradient_change u e q hz hx⟩

example (hw : IsPositiveForm w) (u : FunC) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    Continuous (hw.barEnergy u) ∧ (∀ x, 0 ≤ hw.barEnergy u x) ∧
    hw.barEnergy u (e.val.symm z) =
      (star (barCoeffs (u ∘ e.val.symm) z) ⬝ᵥ hw.chartBarGradient u e z).re ∧
    (hw.barEnergy u (e.val.symm z) = 0 ↔ DifferentiableAt ℂ (u ∘ e.val.symm) z) :=
  ⟨hw.barEnergy_continuous u, hw.barEnergy_nonneg u,
    hw.barEnergy_apply u e hz, hw.barEnergy_eq_zero_iff u e hz⟩

example [CompactSpace X] [PreconnectedSpace X]
    (hw : IsPositiveForm w) (u : FunC) (h : ∀ x, hw.barEnergy u x = 0) :
    ∃ c : ℂ, ∀ x, u x = c :=
  hw.exists_eq_const_of_barEnergy_eq_zero u h

assert_no_sorry LeanGeometry.Kahler.smooth_complex_in_chart
assert_no_sorry LeanGeometry.Kahler.barCoeffs_change
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartBarGradient
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartBarGradient_change
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartBarGradient_smooth
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.barEnergy
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.barEnergy_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.barEnergy_nonneg
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.barEnergy_continuous
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.barEnergy_eq_zero_iff
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_eq_const_of_barEnergy_eq_zero
