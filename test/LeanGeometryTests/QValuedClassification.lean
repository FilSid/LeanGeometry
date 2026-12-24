module

import LeanGeometry.GMT.QValued.DLSBranchClassification
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedClassification
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
variable {n Q : ℕ} [NeZero n] [NeZero Q] {α : ℝ} {F : Source 2 → Sym (Source n) Q}
example (hα : 0 < α) (hc : ContinuousOn F (ball 0 1)) (hh : IsDLSHomogeneous F 0 1 α)
    (hm : IsDirMinimizing (dlsUnitBall (Source 2)) F)
    (hn : ∃ x ∈ ball 0 1, F x ≠ Sym.replicate Q 0) :
    ∃ k P : ℕ, 0 < k ∧ 0 < P ∧ P ≤ Q ∧ k.Coprime P ∧ α = k / (P:ℝ) :=
  dls_proposition_5_1_a hα hc hh hm hn

example (hα : 0 < α) (hc : ContinuousOn F (ball 0 1)) (hh : IsDLSHomogeneous F 0 1 α)
    (hm : IsDirMinimizing (dlsUnitBall (Source 2)) F)
    (hn : ∃ x ∈ ball 0 1, F x ≠ Sym.replicate Q 0) (hz : ∀ x ∈ ball 0 1, sheetBarycenter (F x) = 0) :
    ∃ k P s S m, DLSMonomialExpansion F α k P s S m ∧ (P = 1 → 2 ≤ S.card ∨ 0 < s) ∧
      ∀ g ∈ S, ∃ A : ℂ →L[ℝ] Source n, A ≠ 0 ∧ g = dlsMonomial P k A ∧
        ((1 < P ∨ 0 < s ∨ S.card ≤ 2) → Function.Injective A) :=
  dls_proposition_5_1_centered hα hc hh hm hn hz

end

assert_no_sorry LeanGeometry.QValued.dls_cone_rational
assert_no_sorry LeanGeometry.QValued.dls_cone_expansion
assert_no_sorry LeanGeometry.QValued.dls_proposition_5_1_a
assert_no_sorry LeanGeometry.QValued.dls_monomial_expansion
assert_no_sorry LeanGeometry.QValued.DLSMonomialExpansion
assert_no_sorry LeanGeometry.QValued.dls_proposition_5_1_expansion
assert_no_sorry LeanGeometry.QValued.DLSMonomialExpansion.two_or_zero
assert_no_sorry LeanGeometry.QValued.DLSMonomialExpansion.injective_two
assert_no_sorry LeanGeometry.QValued.dls_proposition_5_1_centered
assert_no_sorry LeanGeometry.QValued.IsCircleSobolev.dilate_values
assert_no_sorry LeanGeometry.QValued.dls_continuous_circle
assert_no_sorry LeanGeometry.QValued.IsDLSHomogeneous.angular_cone
assert_no_sorry LeanGeometry.QValued.IsDLSHomogeneous.exists_cone
assert_no_sorry LeanGeometry.QValued.dls_monomial_pair_minimizing
assert_no_sorry LeanGeometry.QValued.dls_monomial_disjoint
assert_no_sorry LeanGeometry.QValued.dlsMonomial_one
assert_no_sorry LeanGeometry.QValued.dls_monomial_injective_of_zero_sheet
assert_no_sorry LeanGeometry.QValued.dlsMerge_roll
assert_no_sorry LeanGeometry.QValued.dls_pair_coincidence
assert_no_sorry LeanGeometry.QValued.dlsMonomial_rotate
assert_no_sorry LeanGeometry.QValued.dlsMonomial_mem_iff
assert_no_sorry LeanGeometry.QValued.dls_pair_unique
assert_no_sorry LeanGeometry.QValued.dlsMerge
assert_no_sorry LeanGeometry.QValued.dlsMerge_smul
assert_no_sorry LeanGeometry.QValued.dlsMerge_angular
assert_no_sorry LeanGeometry.QValued.dlsMerge_regular
assert_no_sorry LeanGeometry.QValued.dlsMerge_pair

end LeanGeometryTests.QValuedClassification
