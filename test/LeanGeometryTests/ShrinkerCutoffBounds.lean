module

import LeanGeometry.Geometry.Kahler.ConeCutoffBounds
import LeanGeometry.Geometry.Kahler.ConeLocalEnergy
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Util.AssertNoSorry

/-! # The two energy estimates for compact smooth cutoffs -/

open KAWA LeanGeometry.Kahler Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR) (χ : ℕ → FunR)
    {M C b : ℝ} (hM : 0 ≤ M) {H : ℕ → X → ℝ}
    (hG : Integrable (hw.gradientSq f) μ) (hc : ∀ j, HasCompactSupport (χ j))
    (hH : ∀ j, Integrable (H j) μ) (hz : ∀ j, (∫ x, H j x ∂μ) = 0)
    (hp : ∀ j x, 0 ≤ H j x + C)
    (htotal : ∀ j x, hw.gradientSq (χ j) x ≤
      2 * M ^ 2 * hw.gradientSq f x + 2 * M / (j + 1 : ℝ) * (H j x + C))
    (hinner : ∀ j x, f x ≤ b →
      hw.gradientSq (χ j) x ≤ M / (j + 1 : ℝ) * (H j x + C)) :
    ∃ D, (∀ j, (∫ x, hw.gradientSq (χ j) x ∂μ) ≤ D) ∧
      Tendsto (fun j ↦ ∫ x in {x | f x ≤ b}, hw.gradientSq (χ j) x ∂μ) atTop (𝓝 0) :=
  cutoff_energy_bounds (W := fun j ↦ hw.gradientSq (χ j))
    (measurableSet_le f.contMDiff.continuous.measurable measurable_const) hM hG hH hz hp
    (fun j ↦ (hw.gradientSq_continuous (χ j)).integrable_of_hasCompactSupport
      (hw.gradientSq_hasCompactSupport (χ j) (hc j)))
    (fun j ↦ hw.gradientSq_nonneg (χ j)) htotal hinner

assert_no_sorry LeanGeometry.Kahler.cutoff_energy_bounds
