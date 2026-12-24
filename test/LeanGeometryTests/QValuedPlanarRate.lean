module

import LeanGeometry.GMT.QValued.DLSRateEndpoint
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedPlanarRate
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
open TopologicalSpace Filter
open scoped Topology
variable {n Q : ℕ} [NeZero n] [NeZero Q] {R : ℝ} {x : Source 2}
  {f : Source 2 → Sym (Source n) Q}
local notation "V" => (Opens.mk (ball x R) isOpen_ball)
example (hm : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (hz : f x = Sym.replicate Q 0) (hD : 0 < dlsBallEnergy f x R)
    (ht : HasSobolevTrace V f f) :
    ∃ α > (0:ℝ), Tendsto (dlsFrequency f x) (𝓝[>] (0:ℝ)) (𝓝 α) ∧
      ∃ γ > (0:ℝ), ∃ C > (0:ℝ), ∃ H₀ > (0:ℝ), ∃ D₀ > (0:ℝ), D₀ = α*H₀ ∧
        ∀ r ∈ Ioc 0 R, DLSRateBounds f x α γ C H₀ D₀ r :=
  dls_proposition_5_2_up_to_trace hm hc hR hz hD ht

end

assert_no_sorry LeanGeometry.QValued.DLSRateBounds
assert_no_sorry LeanGeometry.QValued.dls_rate_of_limit
assert_no_sorry LeanGeometry.QValued.dls_proposition_5_2
assert_no_sorry LeanGeometry.QValued.dls_proposition_5_2_up_to_trace
assert_no_sorry LeanGeometry.QValued.dlsRateHeight
assert_no_sorry LeanGeometry.QValued.dlsRateEnergy
assert_no_sorry LeanGeometry.QValued.dls_rate_product
assert_no_sorry LeanGeometry.QValued.dls_rate_height_deriv
assert_no_sorry LeanGeometry.QValued.dls_rate_bound
assert_no_sorry LeanGeometry.QValued.dls_formula_5_15
assert_no_sorry LeanGeometry.QValued.dls_formula_5_11
assert_no_sorry LeanGeometry.QValued.dls_rate_filling
assert_no_sorry LeanGeometry.QValued.dlsLoopSq
assert_no_sorry LeanGeometry.QValued.dlsCoeff_deriv
assert_no_sorry LeanGeometry.QValued.dls_smooth_loop_deriv_memLp
assert_no_sorry LeanGeometry.QValued.dls_loop_deriv_sub
assert_no_sorry LeanGeometry.QValued.dls_scalar_gap
assert_no_sorry LeanGeometry.QValued.dls_uniform_gap
assert_no_sorry LeanGeometry.QValued.DLSBallGradient.add
assert_no_sorry LeanGeometry.QValued.dlsLoopSq_ortho
assert_no_sorry LeanGeometry.QValued.dlsLoopSq_add_deriv
assert_no_sorry LeanGeometry.QValued.dls_pair_density
assert_no_sorry LeanGeometry.QValued.dls_pair_power_energy
assert_no_sorry LeanGeometry.QValued.dlsCoeff
assert_no_sorry LeanGeometry.QValued.dlsCoeff_conj
assert_no_sorry LeanGeometry.QValued.dlsPartialFourier
assert_no_sorry LeanGeometry.QValued.dlsLow
assert_no_sorry LeanGeometry.QValued.dlsLow_period
assert_no_sorry LeanGeometry.QValued.dlsLow_smooth
assert_no_sorry LeanGeometry.QValued.dlsCoeff_low
assert_no_sorry LeanGeometry.QValued.dlsCoeff_high
assert_no_sorry LeanGeometry.QValued.dlsCircleMass
assert_no_sorry LeanGeometry.QValued.dlsCircleMass_add
assert_no_sorry LeanGeometry.QValued.IsCircleCover.mass
assert_no_sorry LeanGeometry.QValued.IsCircleCover.rate_competitor
assert_no_sorry LeanGeometry.QValued.dls_rate_competitor
assert_no_sorry LeanGeometry.QValued.dls_rate_scalar
assert_no_sorry LeanGeometry.QValued.dls_rate_height_mono
assert_no_sorry LeanGeometry.QValued.dls_rate_height_scalar
assert_no_sorry LeanGeometry.QValued.dlsLoopSq_coords
assert_no_sorry LeanGeometry.QValued.dlsLoopSq_deriv_coords
assert_no_sorry LeanGeometry.QValued.dls_vector_gap

end LeanGeometryTests.QValuedPlanarRate
