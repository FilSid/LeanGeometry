module

import LeanGeometry
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedRadialTrace
open LeanGeometry.QValued TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Distributions Gradient
attribute [local instance] matchingMetric

variable {d : ℕ} {x : Source (d+1)} {r R : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "V" => (Opens.mk (ball x R) isOpen_ball)
local notation "μB" => volume.restrict (ball x R)

example {u a : Source (d+1) → ℝ} {w : W1p volume V 2}
    (hR : 0 < R) (hw : (W1p.valueL w : X → ℝ) =ᵐ[μB] u) (hc : ContinuousOn u (ball x R))
    (ha : HasBallAverageTrace V (dlsBoundaryMeasure V) u a) :
    Tendsto (fun r => ∫ θ : S, u (x + r • θ.val)^2 ∂σ) (𝓝[<] R)
      (𝓝 (∫ θ : S, a (x + R • θ.val)^2 ∂σ)) :=
  dls_radial_trace_limit hR hw hc ha

variable {n Q : ℕ} {f g : Source (d+1) → Sym (Source n) Q}

example (hm : 2 ≤ d+1)
    (hmin : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (ht : HasSobolevTrace V f g) (hp : ∀ s ∈ Ioo 0 R, 0 < dlsHeight f x s)
    (hr : r ∈ Ioo 0 R) :
    let H := dlsNormalizedHeight f x
    let D := dlsNormalizedEnergy f x
    let I := dlsFrequency f x
    let H₀ := dlsNormalizedHeight g x R
    let I₀ := dlsTraceFrequency f g x R
    0 < dlsHeight g x R ∧ Tendsto I (𝓝[<] R) (𝓝 I₀) ∧
    ((r/R) ^ (2*I₀) * H₀ ≤ H r ∧ H r ≤ (r/R) ^ (2*I r) * H₀) ∧
    (0 < I₀ → I r / I₀ * (r/R) ^ (2*I₀) * D R ≤ D r ∧
      D r ≤ (r/R) ^ (2*I r) * D R) := dls_corollary_3_18_trace hm hmin hc ht hp hr

example (hm : 2 ≤ d+1)
    (hmin : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (ht : HasSobolevTrace V f f) (hp : ∀ s ∈ Ioo 0 R, 0 < dlsHeight f x s)
    {t : ℝ} (hr : 0 < r) (hrt : r < t) (htR : t ≤ R) :
    let H := dlsNormalizedHeight f x
    let D := dlsNormalizedEnergy f x
    let I := dlsFrequency f x
    ((r/t) ^ (2*I t) * H t ≤ H r ∧ H r ≤ (r/t) ^ (2*I r) * H t) ∧
    (0 < I t → I r / I t * (r/t) ^ (2*I t) * D t ≤ D r ∧ D r ≤ (r/t) ^ (2*I r) * D t) :=
  dls_corollary_3_18_up_to_trace hm hmin hc ht hp hr hrt htR

assert_no_sorry LeanGeometry.QValued.dls_toSphere_ac_hausdorff
assert_no_sorry LeanGeometry.QValued.dls_ae_spheres_of_boundary
assert_no_sorry LeanGeometry.QValued.dls_radial_trace_estimate
assert_no_sorry LeanGeometry.QValued.dls_radial_trace_approx
assert_no_sorry LeanGeometry.QValued.dls_radial_trace_norm
assert_no_sorry LeanGeometry.QValued.dls_radial_trace_limit
assert_no_sorry LeanGeometry.QValued.dls_height_trace_limit
assert_no_sorry LeanGeometry.QValued.dlsTraceFrequency
assert_no_sorry LeanGeometry.QValued.dls_corollary_3_18_trace
assert_no_sorry LeanGeometry.QValued.dls_corollary_3_18_up_to_trace

end LeanGeometryTests.QValuedRadialTrace
