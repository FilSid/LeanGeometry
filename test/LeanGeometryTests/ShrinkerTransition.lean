module

import LeanGeometry.Geometry.Kahler.ConeTransition
import LeanGeometry.Geometry.Kahler.ConeCutoffBounds
import LeanGeometry.Geometry.Kahler.DriftContinuity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Util.AssertNoSorry

/-! # From a logarithmic potential to the cutoff energy estimates -/

open KAWA LeanGeometry.Kahler Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯

example [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hw : IsPositiveForm w) (f ℓ : FunR) (b : ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hdr : ∀ x, -C ≤ hw.driftLaplacian f ℓ x)
    (hp : ∀ x, |hw.gradientPair f ℓ x| ≤ C)
    (hG : Integrable (hw.gradientSq f) μ)
    (hc : ∀ j, HasCompactSupport (sublevelCutoff f ℓ b j))
    (htest : ∀ t : FunR, HasCompactSupport t →
      (∫ x, t x * hw.driftLaplacian f ℓ x + hw.gradientPair t ℓ x ∂μ) = 0) :
    let T := sublevelCutoff f ℓ b
    ∃ D, (∀ j, (∫ x, hw.gradientSq (T j) x ∂μ) ≤ D) ∧
      Tendsto (fun j ↦ ∫ x in {x | f x ≤ b}, hw.gradientSq (T j) x ∂μ) atTop (𝓝 0) := by
  intro T
  obtain ⟨M,D,hM,h⟩ := hw.sublevelCutoff_bounds f ℓ b hC hdr hp
  exact cutoff_energy_bounds (C := D) (W := fun j ↦ hw.gradientSq (T j))
    (H := fun j x ↦ T j x * hw.driftLaplacian f ℓ x + hw.gradientPair (T j) ℓ x)
    (measurableSet_le f.contMDiff.continuous.measurable measurable_const) hM hG
    (fun j ↦ hw.integrable_drift_test f ℓ (T j) (hc j)) (fun j ↦ htest (T j) (hc j))
    (fun j x ↦ (h j x).1)
    (fun j ↦ (hw.gradientSq_continuous (T j)).integrable_of_hasCompactSupport
      (hw.gradientSq_hasCompactSupport (T j) (hc j)))
    (fun j ↦ hw.gradientSq_nonneg (T j)) (fun j x ↦ (h j x).2.1) (fun j x ↦ (h j x).2.2)

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.sublevelCutoff_bounds
