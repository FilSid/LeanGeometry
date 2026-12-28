module

import LeanGeometry.Geometry.Kahler.HorizontalSpectrum
import Mathlib.Util.AssertNoSorry

/-! # From pushforward equality and generic rank to an everywhere projection -/

open LeanGeometry.Kahler MeasureTheory Set Filter LinearMap
open scoped InnerProductSpace ENNReal

example {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [μ.IsOpenPosMeasure] {π : X → Y} [SigmaFinite (μ.map π)] {n d : ℕ}
    (hπ : Measurable π) {P : X → E →L[ℂ] E} (hc : Continuous P)
    (hP : ∀ x, (P x).toLinearMap.IsSymmetric) (hn : Module.finrank ℂ E = n)
    (hd : ∀ᵐ x ∂μ, Module.finrank ℂ (LinearMap.range (P x).toLinearMap) = d)
    (hbound : ∀ᵐ x ∂μ, ∀ v, (⟪v, P x v⟫_ℂ).re ∈ Icc (0 : ℝ) (‖v‖ ^ 2))
    (hm : Measurable fun x ↦ ∏ i with (hP x).eigenvalues hn i ≠ 0, (hP x).eigenvalues hn i)
    (hmap : (μ.withDensity (fun x ↦ ENNReal.ofReal
      (∏ i with (hP x).eigenvalues hn i ≠ 0, (hP x).eigenvalues hn i))).map π = μ.map π) :
    ∀ x, P x * P x = P x ∧ trace ℝ E ((P x).toLinearMap.restrictScalars ℝ) = 2 * d := by
  apply projection_and_trace_of_ae (μ := μ) hc
  filter_upwards [ae_projection_of_map_withDensity_eigenvalues_eq
    (P := fun y ↦ (P y).toLinearMap) hπ hP hn hbound hm hmap, hd] with x hx hr
  refine ⟨ContinuousLinearMap.ext fun v ↦ congrArg (fun L : Module.End ℂ E ↦ L v) hx.1, ?_⟩
  exact hx.2.trans (by rw [hr])

assert_no_sorry LeanGeometry.Kahler.ae_projection_of_map_withDensity_eigenvalues_eq
assert_no_sorry LeanGeometry.Kahler.projection_and_trace_of_ae
