module

import LeanGeometry.Bridges.Kahler.ShrinkerMeasureContinuity
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open MeasureTheory Set Filter Function
open scoped ENNReal Topology

example {Y Z : Type*}
    [TopologicalSpace Y] [FirstCountableTopology Y] [TopologicalSpace Z] [T2Space Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasureOnCompacts μ]
    (f : Y × Z → ℝ≥0∞) (hf : Continuous f) (htop : ∀ t, f t ≠ ⊤)
    (hc : HasCompactSupport f) :
    Continuous (fun y ↦ ∫⁻ z, f (y,z) ∂μ) :=
  continuous_lintegral_compact_product μ f hf htop hc

assert_no_sorry LeanGeometry.Kahler.continuous_lintegral_compact_product

example
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TopologicalSpace Y]
    {F : Y → Type*} [∀ y, MeasurableSpace (F y)] (μ : ∀ y, Measure (F y))
    (q : X → Y) (j : ∀ y, F y → X) (hj : ∀ y x, q (j y x) = y)
    (hm : ∀ y, @Measurable (F y) X _ (borel X) (j y))
    (f : X → ℝ≥0∞) (hf : @Measurable X ℝ≥0∞ (borel X) _ f)
    {y : Y} (hproper : ∃ K ∈ 𝓝 y, IsCompact (q ⁻¹' K))
    (hlocal : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ φ : X → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Continuous (fun t ↦ ∫⁻ a, f (j t a) * ENNReal.ofReal (φ (j t a)) ∂μ t)) :
    ContinuousAt (fun t ↦ ∫⁻ a, f (j t a) ∂μ t) y :=
  continuousAt_fiber_lintegral_of_local μ q j hj hm f hf hproper hlocal

assert_no_sorry LeanGeometry.Kahler.continuousAt_fiber_lintegral_of_local
