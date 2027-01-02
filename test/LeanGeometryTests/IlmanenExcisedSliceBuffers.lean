module

import LeanGeometry.Ilmanen1995.ClosedDiscreteConcentration
import LeanGeometry.Ilmanen1995.ExcisedSliceBuffers
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith

/-! # Buffered excisions from the actual concentration set -/

namespace LeanGeometryTests.IlmanenExcisedSliceBuffers

open LeanGeometry.Ilmanen1995 MeasureTheory Metric Set

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]

-- Allow arbitrary later choices in the outer and inner intervals. Use the closed
-- inner balls of (iii) and also the open inner balls of the compact cut.
example {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} {N Q : Set E}
    {ε : ℝ} {B : ℝ → ℝ} (hQ : HasCurvatureConcentrationSet S Λ N Q ε B)
    {cap : E → ℝ} (hcap : ∀ q ∈ Q, 0 < cap q) (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (a b δ : ℝ) (F : Set E), L < a ∧ 0 < a ∧ a < b ∧ 0 < δ ∧ 4 * δ < η ∧
      F.Finite ∧ F ⊆ Q ∧ Disjoint (Icc a b) ((fun q : E ↦ ‖q‖) '' Q) ∧
      ∀ R ∈ Ioo a b, ∀ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo 0 δ) →
        Q ∩ closedBall 0 R = F ∧
        (∀ q ∈ F, 4 * r q < cap q ∧ closedBall q (4 * r q) ⊆ ball 0 R) ∧
        F.PairwiseDisjoint (fun q ↦ closedBall q (4 * r q)) ∧
        (∀ q ∈ Q, q ∉ F → Disjoint (closedBall q (4 * r q)) (closedBall 0 R)) ∧
        (⋃ q ∈ Q, closedBall q (r q)) ∩ closedBall 0 R = (⋃ q ∈ F, closedBall q (r q)) ∧
        ball 0 R \ (⋃ q ∈ Q, closedBall q (r q)) = ball 0 R \ (⋃ q ∈ F, closedBall q (r q)) ∧
        closedBall 0 R \ (⋃ q ∈ Q, ball q (r q)) = closedBall 0 R \ (⋃ q ∈ F, ball q (r q)) := by
  obtain ⟨a,b,δ,F,hL,hη',h⟩ := exists_excisedSliceBuffer
    (fun R hR ↦ (hQ.2.2.2.2.2.1 R hR).1) hcap L hη
  refine ⟨a,b,δ,F,hL,h.a_pos,h.lt,h.width_pos,hη',h.finite,h.subset,h.disjoint_norm_image,?_⟩
  intro R hR r hr
  have hR' : R ∈ Icc a b := Ioo_subset_Icc_self hR
  have h4 (q : E) (hq : q ∈ Q) : 4 * r q ≤ 4 * δ := by linarith only [(hr q hq).2]
  have hU (q : E) (hq : q ∈ Q) : closedBall q (r q) ⊆ closedBall q (4 * δ) :=
    closedBall_subset_closedBall (by linarith only [(hr q hq).2, h.width_pos])
  refine ⟨h.inter_closedBall_eq hR', ?_, h.pairwiseDisjoint (fun q hq ↦ (hr q (h.subset hq)).2.le),
    ?_, h.biUnion_inter_closedBall hR' hU,
    h.sdiff_biUnion (ball_subset_closedBall.trans (closedBall_subset_closedBall hR'.2)) hU,
    h.sdiff_biUnion (closedBall_subset_closedBall hR'.2)
      (fun q hq ↦ ball_subset_closedBall.trans (hU q hq))⟩
  · intro q hq
    have hle := h4 q (h.subset hq)
    exact ⟨hle.trans_lt (h.below q hq), (closedBall_subset_closedBall hle).trans
      ((h.inside q hq).trans (ball_subset_ball hR'.1))⟩
  · intro q hq hq'
    exact (h.outside q hq hq').mono (closedBall_subset_closedBall (h4 q hq))
      (closedBall_subset_closedBall hR'.2)

assert_no_sorry ExcisedSliceBuffer
assert_no_sorry exists_excisedSliceBuffer
assert_no_sorry ExcisedSliceBuffer.inter_closedBall_eq
assert_no_sorry ExcisedSliceBuffer.disjoint_norm_image
assert_no_sorry ExcisedSliceBuffer.pairwiseDisjoint
assert_no_sorry ExcisedSliceBuffer.biUnion_inter_closedBall
assert_no_sorry ExcisedSliceBuffer.sdiff_biUnion

end LeanGeometryTests.IlmanenExcisedSliceBuffers
