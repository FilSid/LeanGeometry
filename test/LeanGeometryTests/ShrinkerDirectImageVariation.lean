module

import LeanGeometry.Bridges.Kahler.DirectImageVariation
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex Filter Set MeasureTheory
open scoped ContDiff Topology

variable {d : ℕ}
local notation "V" => (Fin d → ℂ)
local notation "Cov" => (V →L[ℝ] ℝ)

noncomputable example (v : V) : Cov →L[ℝ] ℂ := holomorphicPartAt v

example (v : V) (D : Cov) : holomorphicPartAt v D = holomorphicPart D v :=
  holomorphicPartAt_apply v D

variable {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace X]
    [ChartedSpace A X] {U : Set (Fin d → ℂ)} {y : Fin d → ℂ} {f : (Fin d → ℂ) → X → ℝ}

example (hf : IsSmoothFamilyOn A f U) (hU : IsOpen U)
    (hy : y ∈ U) (v : V) :
    Continuous (fun x ↦ localDDC (fun t ↦ f t x) y ![v,I • v]) :=
  hf.continuous_localDDC hU hy v

variable [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]

example (hf : IsSmoothFamilyOn A f U) (hU : IsOpen U)
    (hy : y ∈ U) (hzero : ∀ x, f y x = 0) {c : ℝ}
    (hc : (fun t ↦ ∫ x, Real.exp (f t x) ∂μ) =ᶠ[𝓝 y] fun _ ↦ c) (v : V) :
    let S := fun x ↦ holomorphicPart (fderiv ℝ (fun t ↦ f t x) y) v
    (∫ x, S x ∂μ) = 0 ∧
      (∫ x, ‖S x‖ ^ 2 ∂μ) = ∫ x, -(localDDC (fun t ↦ f t x) y ![v,I • v]) / 2 ∂μ :=
  hf.variation_of_integral_exp_eq_const μ hU hy hzero hc v

assert_no_sorry LeanGeometry.Kahler.holomorphicPartAt
assert_no_sorry LeanGeometry.Kahler.holomorphicPartAt_apply
assert_no_sorry LeanGeometry.Kahler.IsSmoothFamilyOn.continuous_localDDC
assert_no_sorry LeanGeometry.Kahler.IsSmoothFamilyOn.variation_of_integral_exp_eq_const
