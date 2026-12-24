module

import LeanGeometry.GMT.QValued.DLSRateTangent
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedPlanarTangent
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
open scoped Topology
example {n Q : ℕ} [NeZero n] [NeZero Q] {f : Source 2 → Sym (Source n) Q}
    {x : Source 2} {R : ℝ} (hm : IsDirMinimizing ⟨ball x R,isOpen_ball⟩ f)
    (hc : ContinuousOn f (ball x R)) (hR : 0 < R)
    (hz : f x = Sym.replicate Q 0) (hD : 0 < dlsBallEnergy f x R) :
    ∃ (α : ℝ) (g : Source 2 → Sym (Source n) Q), 0 < α ∧ IsDLSTangent g α ∧
      TendstoLocallyUniformly (dlsBlowup f x) g (𝓝[>] (0:ℝ)) :=
  dls_theorem_5_3_of_energy hm hc hR hz hD
example {n Q : ℕ} [NeZero n] [NeZero Q] {f : Source 2 → Sym (Source n) Q}
    {x : Source 2} {R : ℝ} (hm : IsDirMinimizing ⟨ball x R,isOpen_ball⟩ f)
    (hc : ContinuousOn f (ball x R)) (hR : 0 < R)
    (hz : f x = Sym.replicate Q 0) (hD : ∀ r ∈ Ioo 0 R, 0 < dlsBallEnergy f x r) :
    ∃ (α : ℝ) (g : Source 2 → Sym (Source n) Q), 0 < α ∧ IsDLSTangent g α ∧
      TendstoLocallyUniformly (dlsBlowup f x) g (𝓝[>] (0:ℝ)) :=
  dls_theorem_5_3 hm hc hR hz hD
end

assert_no_sorry LeanGeometry.QValued.HasQFDerivAt.coordinate_defect
assert_no_sorry LeanGeometry.QValued.dls_weak_coordinate_defect
assert_no_sorry LeanGeometry.QValued.dls_rate_coordinate
assert_no_sorry LeanGeometry.QValued.dls_defect_weak_test
assert_no_sorry LeanGeometry.QValued.dlsRateTest
assert_no_sorry LeanGeometry.QValued.dls_rate_test_deriv
assert_no_sorry LeanGeometry.QValued.dls_rate_test_monotone
assert_no_sorry LeanGeometry.QValued.dls_rate_energy_limit
assert_no_sorry LeanGeometry.QValued.dls_rate_test_eq
assert_no_sorry LeanGeometry.QValued.dls_rate_test_limit
assert_no_sorry LeanGeometry.QValued.dls_rate_coordinate_unique
assert_no_sorry LeanGeometry.QValued.HasDLSBlowupLimit.planar_unique
assert_no_sorry LeanGeometry.QValued.dls_theorem_5_3
assert_no_sorry LeanGeometry.QValued.dls_theorem_5_3_of_energy

end LeanGeometryTests.QValuedPlanarTangent
