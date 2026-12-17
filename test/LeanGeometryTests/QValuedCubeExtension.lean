module

import LeanGeometry.GMT.QValued.DLSCubeExtension
import LeanGeometry.GMT.QValued.DLSRollEnergy
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedCubeExtension
open LeanGeometry.QValued MeasureTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

example (Q : ℕ) [NeZero Q] :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ {m n : ℕ} [NeZero m] (a : Source m) {R : ℝ} (_ : 0 < R)
      (f : Source m → Sym (Source n) Q) {K : ℝ≥0},
      LipschitzOnWith K f (frontier (dlsClosedCube a R)) →
      ∃ g : Source m → Sym (Source n) Q,
        LipschitzOnWith (C*K) g (dlsClosedCube a R) ∧
        EqOn f g (frontier (dlsClosedCube a R)) ∧
        ∀ (P : Source n) (r : ℝ),
          (∀ x ∈ frontier (dlsClosedCube a R), matchingDist (f x) (Sym.replicate Q P) ≤ r) →
          ∀ x, matchingDist (g x) (Sym.replicate Q P) ≤ r :=
  dls_lemma_1_8 Q

example {P K Q n : ℕ} [NeZero P] [NeZero K] [NeZero n]
    (h : P*K=Q) {ζ a : Source 2 → Sym (Source n) K} {E : ℝ}
    (hζ : HasDirichletEnergy (ball 0 1) ζ E)
    (ht : HasSobolevTrace (dlsUnitBall (Source 2)) ζ a) :
    (∃ e, HasDirichletEnergy (ball 0 1) (dlsRoll h ζ) e ∧ e ≤ E) ∧
      HasSobolevTrace (dlsUnitBall (Source 2)) (dlsRoll h ζ) (dlsRoll h a) :=
  dlsRoll_energy_trace h hζ ht

example {n P K Q : ℕ} (h : P*K=Q) (ζ : Source 2 → Sym (Source n) K) (z : ℂ) :
    (dlsRoll h ζ (dlsPlane (z^P))).val =
      ∑ i : Fin P, (ζ (dlsPlane (dlsRootOrbit z i))).val :=
  dlsRoll_val h ζ z

assert_no_sorry LeanGeometry.QValued.dlsMean
assert_no_sorry LeanGeometry.QValued.dlsMean_near
assert_no_sorry LeanGeometry.QValued.dlsMean_compare
assert_no_sorry LeanGeometry.QValued.dls_match_sheets
assert_no_sorry LeanGeometry.QValued.dls_match_of_labels
assert_no_sorry LeanGeometry.QValued.dlsWeights
assert_no_sorry LeanGeometry.QValued.dlsWeights_nonneg
assert_no_sorry LeanGeometry.QValued.dlsWeights_sum
assert_no_sorry LeanGeometry.QValued.dlsWeights_support
assert_no_sorry LeanGeometry.QValued.dlsWeights_variation
assert_no_sorry LeanGeometry.QValued.dlsGapScale
assert_no_sorry LeanGeometry.QValued.dlsGapBound
assert_no_sorry LeanGeometry.QValued.dlsGapScale_bounds
assert_no_sorry LeanGeometry.QValued.dlsGapScore
assert_no_sorry LeanGeometry.QValued.dlsGapScore_nonneg
assert_no_sorry LeanGeometry.QValued.dlsGapScore_avoids
assert_no_sorry LeanGeometry.QValued.dlsGapScore_sum
assert_no_sorry LeanGeometry.QValued.dlsGapScore_lip
assert_no_sorry LeanGeometry.QValued.dlsCluster
assert_no_sorry LeanGeometry.QValued.dlsCluster_near
assert_no_sorry LeanGeometry.QValued.dlsCluster_gap
assert_no_sorry LeanGeometry.QValued.dlsGapBound_pos
assert_no_sorry LeanGeometry.QValued.dlsSmoothCost
assert_no_sorry LeanGeometry.QValued.dlsSmoothCost_pos
assert_no_sorry LeanGeometry.QValued.dlsSmoothSheet
assert_no_sorry LeanGeometry.QValued.dlsSmoothSheet_near
assert_no_sorry LeanGeometry.QValued.dlsSmoothSheet_close
assert_no_sorry LeanGeometry.QValued.dlsMix
assert_no_sorry LeanGeometry.QValued.dlsMix_near
assert_no_sorry LeanGeometry.QValued.dlsMixCost
assert_no_sorry LeanGeometry.QValued.dlsMix_close
assert_no_sorry LeanGeometry.QValued.dls_cube_blend
assert_no_sorry LeanGeometry.QValued.dls_lemma_1_8
assert_no_sorry LeanGeometry.QValued.dls_flatten_card
assert_no_sorry LeanGeometry.QValued.dlsFlatten
assert_no_sorry LeanGeometry.QValued.dlsFlatten_val
assert_no_sorry LeanGeometry.QValued.dlsRoll
assert_no_sorry LeanGeometry.QValued.dlsRoll_val
assert_no_sorry LeanGeometry.QValued.dlsRoll_cpow_val
assert_no_sorry LeanGeometry.QValued.dlsRoll_congr
assert_no_sorry LeanGeometry.QValued.dls_match_blocks
assert_no_sorry LeanGeometry.QValued.dlsBlockVector
assert_no_sorry LeanGeometry.QValued.dls_match_encoded_blocks
assert_no_sorry LeanGeometry.QValued.dls_block_cover
assert_no_sorry LeanGeometry.QValued.dls_energy_le_of_piecewise_short
assert_no_sorry LeanGeometry.QValued.dlsEncodedRoll
assert_no_sorry LeanGeometry.QValued.dlsRoll_dist_le
assert_no_sorry LeanGeometry.QValued.dlsRoll_le_encoded
assert_no_sorry LeanGeometry.QValued.dlsRoll_energy_trace

end LeanGeometryTests.QValuedCubeExtension
