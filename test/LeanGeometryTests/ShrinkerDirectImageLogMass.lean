module

import LeanGeometry.Bridges.Kahler.DirectImageLogMass
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Complex Set MeasureTheory
open scoped ContDiff

variable {d : ℕ} {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace X] [ChartedSpace A X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {U : Set (Fin d → ℂ)} {y : Fin d → ℂ}
    {f : (Fin d → ℂ) → X → ℝ} (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]
local notation "V" => (Fin d → ℂ)

example (hf : IsSmoothFamilyOn A f U) (hU : IsOpen U)
    (hy : y ∈ U) (hzero : ∀ x, f y x = 0) (v : V) :
    let m := fun t ↦ ∫ x, Real.exp (f t x) ∂μ
    let S := fun x ↦ holomorphicPart (fderiv ℝ (fun t ↦ f t x) y) v
    (∫ x, ‖S x - (∫ z, S z ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) =
      (∫ x, -(localDDC (fun t ↦ f t x) y ![v,I • v]) / 2 ∂μ) +
        μ.real univ * (localDDC (Real.log ∘ m) y ![v,I • v] / 2) :=
  hf.localDDC_log_integral_exp μ hU hy hzero v

assert_no_sorry LeanGeometry.Kahler.IsSmoothFamilyOn.localDDC_log_integral_exp
