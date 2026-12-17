module

import LeanGeometry.GMT.QValued.DLSPairArea
import LeanGeometry.GMT.QValued.DLSPairComparison
import LeanGeometry.GMT.QValued.DLSPairConformal
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedBranchConformal
open LeanGeometry.QValued MeasureTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {n Q k : ℕ} [NeZero n] [NeZero Q] {α : ℝ} {F : Source 2 → Sym (Source n) Q}

example (A : ℂ →L[ℝ] Source n) (hk : 0 < k)
    (hm : IsDirMinimizing (dlsUnitBall (Source 2)) (fun x =>
      dlsJoin rfl (dlsMonomial 1 k A x) (dlsMonomial 1 k (-A) x)))
    (z w : ℂ) (h : ‖z‖ = ‖w‖) : ‖A z‖ = ‖A w‖ :=
  dls_conformal_pair n k A hk hm z w h

example (hα : 0 < α)
    (hc : ContinuousOn F (ball 0 1)) (hh : IsDLSHomogeneous F 0 1 α)
    (hm : IsDirMinimizing (dlsUnitBall (Source 2)) F)
    (hz : ∀ x ∈ ball (0:Source 2) 1, sheetBarycenter (F x) = 0)
    (hn : ∃ x ∈ ball (0:Source 2) 1, F x ≠ Sym.replicate Q 0) :
    ∃ k P s S m, DLSMonomialExpansion F α k P s S m ∧
      (P = 1 → 2 ≤ S.card ∨ 0 < s) ∧
      ∀ g ∈ S, ∃ A : ℂ →L[ℝ] Source n, Function.Injective A ∧ g = dlsMonomial P k A :=
  dls_proposition_5_1 hα hc hh hm hz hn

assert_no_sorry LeanGeometry.QValued.DLSConformalPair
assert_no_sorry LeanGeometry.QValued.dls_monomial_pair_centered
assert_no_sorry LeanGeometry.QValued.dls_conformal_of_differences
assert_no_sorry LeanGeometry.QValued.dls_monomial_injective_of_conformal_pair
assert_no_sorry LeanGeometry.QValued.dls_proposition_5_1_of_conformal
assert_no_sorry LeanGeometry.QValued.dls_power_area
assert_no_sorry LeanGeometry.QValued.dls_disk_reciprocal
assert_no_sorry LeanGeometry.QValued.dls_pair_scalar_bound
assert_no_sorry LeanGeometry.QValued.dlsOpposite
assert_no_sorry LeanGeometry.QValued.dlsOpposite_neg
assert_no_sorry LeanGeometry.QValued.dlsOpposite_dist
assert_no_sorry LeanGeometry.QValued.dlsPairRoot
assert_no_sorry LeanGeometry.QValued.dlsPairRoot_eq
assert_no_sorry LeanGeometry.QValued.dlsPairRoot_continuous
assert_no_sorry LeanGeometry.QValued.dlsRootBound
assert_no_sorry LeanGeometry.QValued.dlsPairRoot_energy
assert_no_sorry LeanGeometry.QValued.dlsStretch
assert_no_sorry LeanGeometry.QValued.dlsStretch_apply
assert_no_sorry LeanGeometry.QValued.dlsUnstretch
assert_no_sorry LeanGeometry.QValued.dlsUnstretch_cancel
assert_no_sorry LeanGeometry.QValued.dlsEllipseCenter
assert_no_sorry LeanGeometry.QValued.dls_ellipse_center
assert_no_sorry LeanGeometry.QValued.dlsEllipse
assert_no_sorry LeanGeometry.QValued.dlsEllipse_smooth
assert_no_sorry LeanGeometry.QValued.dlsEllipse_eq
assert_no_sorry LeanGeometry.QValued.dlsEllipse_boundary
assert_no_sorry LeanGeometry.QValued.dlsEllipse_reciprocal
assert_no_sorry LeanGeometry.QValued.dlsEllipse_deriv
assert_no_sorry LeanGeometry.QValued.dlsEllipseCoefficient
assert_no_sorry LeanGeometry.QValued.dlsEllipse_density_le
assert_no_sorry LeanGeometry.QValued.dlsEllipse_competitor
assert_no_sorry LeanGeometry.QValued.dlsPair_comparison
assert_no_sorry LeanGeometry.QValued.dls_conformal_pair
assert_no_sorry LeanGeometry.QValued.dls_proposition_5_1

end LeanGeometryTests.QValuedBranchConformal
