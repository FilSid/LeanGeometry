module

import LeanGeometry.GMT.QValued.DLSBranchMonomial
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedBranch
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
open InnerProductSpace
variable {n Q : ℕ} [NeZero n] {α : ℝ}

example {u : ℂ → Source n} (hu : HarmonicOnNhd u (ball 0 1)) (hz : u 0 = 0)
    (hs : ∀ z : ℂ, ∀ t : ℝ, 0 < t → u (t • z) = t ^ α • u z) (hne : ∃ z, u z ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ α = k ∧ ∃ L : ℂ →L[ℝ] Source n, L ≠ 0 ∧ ∀ z : ℂ, u z = L (z^k) :=
  dls_homogeneous_harmonic_branch hu hz hs hne

example {f : ℝ → Sym (Source n) Q} (hf : IsCircleIrreducible 2 f)
    (hα : 0 < α) (hm : IsDirMinimizing (dlsUnitBall (Source 2)) (dlsAngularCone α f))
    (hn : ∃ x, dlsAngularCone α f x ≠ Sym.replicate Q 0) :
    ∃ k : ℕ, 0 < k ∧ α = k / (Q:ℝ) ∧ k.Coprime Q ∧
      ∃ A : ℂ →L[ℝ] Source n, A ≠ 0 ∧ (1 < Q → Function.Injective A) ∧
        dlsAngularCone α f = dlsMonomial Q k A :=
  hf.monomial hα hm hn

end

assert_no_sorry LeanGeometry.QValued.dls_rolled_branch_minimizing
assert_no_sorry LeanGeometry.QValued.dls_rolled_branch_harmonic
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.join
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.of_join
assert_no_sorry LeanGeometry.QValued.dlsAngularCone
assert_no_sorry LeanGeometry.QValued.dlsAngularCone_join
assert_no_sorry LeanGeometry.QValued.IsCircleCover.roll_branch
assert_no_sorry LeanGeometry.QValued.IsCircleSobolev.cone
assert_no_sorry LeanGeometry.QValued.dls_minimizing_cone_split
assert_no_sorry LeanGeometry.QValued.IsCircleCover.harmonic_branch
assert_no_sorry LeanGeometry.QValued.dlsBranch
assert_no_sorry LeanGeometry.QValued.dlsBranchFrame
assert_no_sorry LeanGeometry.QValued.dlsBranchFrame_apply
assert_no_sorry LeanGeometry.QValued.dlsBranch_zero
assert_no_sorry LeanGeometry.QValued.dlsBranch_phase
assert_no_sorry LeanGeometry.QValued.dlsBranch_smul
assert_no_sorry LeanGeometry.QValued.dlsBranch_polar
assert_no_sorry LeanGeometry.QValued.dlsBranch_continuous
assert_no_sorry LeanGeometry.QValued.dlsBranchFrame_memLp
assert_no_sorry LeanGeometry.QValued.dlsBranch_memLp
assert_no_sorry LeanGeometry.QValued.dlsBranch_gradient
assert_no_sorry LeanGeometry.QValued.dlsMonomial
assert_no_sorry LeanGeometry.QValued.IsCircleIrreducible.cone_nodup
assert_no_sorry LeanGeometry.QValued.dls_monomial_coprime
assert_no_sorry LeanGeometry.QValued.dls_monomial_injective
assert_no_sorry LeanGeometry.QValued.IsCircleCover.monomial
assert_no_sorry LeanGeometry.QValued.IsCircleIrreducible.monomial
assert_no_sorry LeanGeometry.QValued.dls_homogeneous_harmonic_branch
assert_no_sorry LeanGeometry.QValued.dls_harmonic_plane

end LeanGeometryTests.QValuedBranch
