module

import LeanGeometry.GMT.QValued.DLSCircleRolling
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedCircleEnergy
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
open MeasureTheory
example {n Q : ℕ} (hQ : 0 < Q) {h : ℝ → EuclideanSpace ℝ (Fin n)}
    (he : h (2*Real.pi) = h 0)
    (ha : AbsolutelyContinuousOnInterval h 0 (2*Real.pi))
    (hd : MemLp (deriv h) 2 (volume.restrict (Icc 0 (2*Real.pi)))) :
    HasCircleEnergy (rollCircle Q h) ((1 / (Q:ℝ)) * ∫ t in Icc 0 (2*Real.pi), ‖deriv h t‖^2) :=
  dls_lemma_3_12_boundary hQ he ha hd

example {n Q : ℕ} (hQ : 0 < Q) {h : ℝ → EuclideanSpace ℝ (Fin n)}
    {f : ℝ → Sym (EuclideanSpace ℝ (Fin n)) Q} (hh : IsCircleCover 2 f h) :
    HasCircleEnergy f ((1 / (Q:ℝ)) * ∫ t in Icc 0 (2*Real.pi), ‖deriv h t‖^2) :=
  hh.energy hQ

end

assert_no_sorry LeanGeometry.QValued.HasCircleEnergy
assert_no_sorry LeanGeometry.QValued.HasCircleEnergy.unique
assert_no_sorry LeanGeometry.QValued.HasCircleEnergy.nonneg
assert_no_sorry LeanGeometry.QValued.IsCircleSobolev.energy
assert_no_sorry LeanGeometry.QValued.IsCircleSobolev.energy_of_selection
assert_no_sorry LeanGeometry.QValued.dls_ac_dist_le_integral
assert_no_sorry LeanGeometry.QValued.isCircleSelection_of_integral
assert_no_sorry LeanGeometry.QValued.rollCircle
assert_no_sorry LeanGeometry.QValued.rollCircle_closed
assert_no_sorry LeanGeometry.QValued.dlsRootAngle_quasiMeasurePreserving
assert_no_sorry LeanGeometry.QValued.dlsRootAngle_memLp
assert_no_sorry LeanGeometry.QValued.rollCircle_sobolev
assert_no_sorry LeanGeometry.QValued.dlsRootAngle_integral_sum
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_12_boundary
assert_no_sorry LeanGeometry.QValued.IsCircleCover.energy

end LeanGeometryTests.QValuedCircleEnergy
