module

import LeanGeometry.Analysis.DiracSmoothingCommutator
import Mathlib.Util.AssertNoSorry

/-! # Tests of approximation and first-order commutation for scalar complex functions -/

open DiracSmoothing MeasureTheory Filter ContinuousLinearMap
open scoped Topology ENNReal Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {u a : E → ℂ} {k : E → ℝ} [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

example {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hu : MemLp u p μ) (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k)
    (hk1 : ∫ z, k z ∂μ = 1) :
    Tendsto (fun r ↦ eLpNorm ((dilateKernel r k ⋆[lsmul ℝ ℝ, μ] u) - u) p μ)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_eLpNorm_dilateKernel_convolution_sub hp hp' hu hk hkc hk1

example {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hu : MemLp u p μ) (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k)
    (ha : ContDiff ℝ 1 a) (hac : HasCompactSupport a) (v : E) :
    Tendsto (fun r ↦ eLpNorm (fun x ↦
      a x * fderiv ℝ (dilateKernel r k ⋆[lsmul ℝ ℝ, μ] u) x v -
      ∫ y, -(fderiv ℝ (fun t ↦ dilateKernel r k (x - t) • a t) y v) * u y ∂μ) p μ)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_eLpNorm_friedrichs_commutator hp hp' hu hk hkc ha hac v

example {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hu : MemLp u p μ) (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k)
    (hk1 : ∫ z, k z ∂μ = 1) (ha : MemLp a ∞ μ) :
    Tendsto (fun r ↦ eLpNorm (fun x ↦
      a x * (dilateKernel r k ⋆[lsmul ℝ ℝ, μ] u) x -
      ∫ y, dilateKernel r k (x - y) • (a y * u y) ∂μ) p μ)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_eLpNorm_mul_commutator hp hp' hu hk hkc hk1 ha

assert_no_sorry DiracSmoothing.tendsto_eLpNorm_dilateKernel_convolution_sub
assert_no_sorry DiracSmoothing.tendsto_eLpNorm_friedrichs_commutator
assert_no_sorry DiracSmoothing.tendsto_eLpNorm_mul_commutator
