module

import LeanGeometry.Analysis.DiracSmoothingEstimate
import Mathlib.Util.AssertNoSorry

/-! # Rescaling and cancellation estimates for local Dirac smoothing -/

open DiracSmoothing MeasureTheory Filter
open scoped Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {w : E → ℝ} {r : ℝ}

example (r : ℝ) (w : E → ℝ) (z : E) :
    dilateKernel r w z = (r ^ Module.finrank ℝ E)⁻¹ * w (r⁻¹ • z) := rfl

example {n : ℕ∞} (hw : ContDiff ℝ n w) (r : ℝ) :
    ContDiff ℝ n (dilateKernel r w) :=
  contDiff_dilateKernel hw r

example (hw : HasCompactSupport w) (hr : r ≠ 0) :
    HasCompactSupport (dilateKernel r w) :=
  hasCompactSupport_dilateKernel hw hr

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

example (w : E → ℝ) (hr : 0 < r) :
    ∫ z, dilateKernel r w z ∂μ = ∫ z, w z ∂μ :=
  integral_dilateKernel w hr

example {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {u : E → ℂ} (hu : MemLp u p μ) (hw : Continuous w) (hwc : HasCompactSupport w)
    {R : ℝ → E → E → ℂ} (hR : ∀ r > 0, Continuous (Function.uncurry (R r)))
    (hbound : ∀ r > 0, ∀ x z, ‖R r x z‖ ≤ ‖dilateKernel r w z‖) :
    Tendsto (fun r ↦ eLpNorm (fun x ↦ ∫ z, R r x z * (u (x - z) - u x) ∂μ) p μ)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_eLpNorm_integral_mul_translate_sub hp hp' hu hw hwc hR hbound

assert_no_sorry DiracSmoothing.dilateKernel
assert_no_sorry DiracSmoothing.contDiff_dilateKernel
assert_no_sorry DiracSmoothing.hasCompactSupport_dilateKernel
assert_no_sorry DiracSmoothing.integral_dilateKernel
assert_no_sorry DiracSmoothing.tendsto_eLpNorm_integral_mul_translate_sub
