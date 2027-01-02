module

public import LeanGeometry.Ilmanen1995.ExcisedSliceBuffers
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Nested comparison windows away from the concentration set

For the comparison on pp. 24–25 of Ilmanen (1995), reserve one compact
region for all admissible radii. The larger compact neighborhoods leave
room for moving points while remaining off the concentration set.
-/

namespace LeanGeometry.Ilmanen1995

open Metric Set

/-- A single positive margin works for both successive enlargements.
All windows are chosen before fixing the material index. -/
public theorem exists_compact_comparison_windows {E : Type*} [MetricSpace E] [ProperSpace E]
    {K Q : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) (hQ : IsClosed Q) :
    ∃ U K' K₀ Kbig Kplus : Set E, ∃ μ : ℝ, IsOpen U ∧ K ⊆ U ∧
      closure U ⊆ interior K' ∧ IsCompact K' ∧ K' ⊆ interior K₀ ∧
      0 < μ ∧ thickening μ K₀ ⊆ interior Kbig ∧ IsCompact Kbig ∧
      thickening μ Kbig ⊆ Kplus ∧ IsCompact Kplus ∧ Kplus ⊆ Qᶜ := by
  obtain ⟨d, hd, hsafe⟩ := hK.exists_cthickening_subset_open hQ.isOpen_compl hKQ
  let μ := d / 5
  have hμ : 0 < μ := by unfold μ; positivity
  have hnest {x y : ℝ} (hy : 0 < y) (hxy : x < y) :
      cthickening x K ⊆ interior (cthickening y K) :=
    (cthickening_subset_thickening' hy hxy K).trans (thickening_subset_interior_cthickening y K)
  refine ⟨thickening μ K, cthickening (2 * μ) K, cthickening (3 * μ) K,
    cthickening (μ + 3 * μ) K, cthickening d K, μ, isOpen_thickening,
    self_subset_thickening hμ K, (closure_thickening_subset_cthickening _ _).trans
      (hnest (by positivity) (by linarith)), hK.cthickening, hnest (by positivity) (by linarith),
    hμ, (thickening_cthickening_subset μ (by positivity) K).trans
      (thickening_subset_interior_cthickening _ _), hK.cthickening,
    (thickening_cthickening_subset μ (by positivity) K).trans
      (thickening_subset_cthickening_of_le ?_ K), hK.cthickening, hsafe⟩
  unfold μ
  linarith

/-- The entire outer band, all active inner bands and every allowed cut
lie in one compact set. Inactive centers lie outside the closed outer ball,
so only the active holes are needed to separate this set from `Q`. -/
public theorem ExcisedSliceBuffer.exists_compact_comparison_set
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {Q Z : Set E} {cap : E → ℝ} {a b δ : ℝ} (H : ExcisedSliceBuffer Q cap Z a b δ) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ Qᶜ ∧ {z | dist z 0 ∈ Icc a b} ⊆ K ∧
      (∀ q ∈ Z, {z | dist z q ∈ Icc (δ / 2) δ} ⊆ K) ∧
      ∀ R ∈ Ioo a b, ∀ r : E → ℝ, (∀ q ∈ Z, r q ∈ Ioo (δ / 2) δ) →
        (closedBall 0 R \ ⋃ q ∈ Z, ball q (r q)) ⊆ K ∧
        (ball 0 R \ ⋃ q ∈ Z, closedBall q (r q)) ⊆ K ∧
        (closedBall 0 R \ ⋃ q ∈ Q, ball q (r q)) ⊆ K ∧
        (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) ⊆ K := by
  let K := closedBall (0 : E) b \ ⋃ q ∈ Z, ball q (δ / 2)
  have hsmall (q : E) : ball q (δ / 2) ⊆ closedBall q (4 * δ) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith only [H.width_pos]))
  refine ⟨K, (isCompact_closedBall (0 : E) b).diff (isOpen_iUnion fun _ ↦
    isOpen_iUnion fun _ ↦ isOpen_ball), ?_, ?_, ?_, ?_⟩
  · intro x hx hxQ
    have hxZ : x ∈ Z := by
      rw [← H.inter_closedBall_eq (right_mem_Icc.mpr H.lt.le)]
      exact ⟨hxQ, hx.1⟩
    exact hx.2 (mem_iUnion₂.mpr ⟨x, hxZ, mem_ball_self (half_pos H.width_pos)⟩)
  · intro x hx
    refine ⟨mem_closedBall.mpr hx.2, ?_⟩
    intro hm
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hm
    exact hx.1.not_gt (mem_ball.mp (H.inside q hq (hsmall q hxq)))
  · intro q hq x hx
    have hxq : x ∈ closedBall q (4 * δ) :=
      mem_closedBall.mpr (hx.2.trans (by linarith only [H.width_pos]))
    refine ⟨ball_subset_closedBall (ball_subset_ball H.lt.le (H.inside q hq hxq)), ?_⟩
    intro hm
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hm
    by_cases he : q = p
    · subst p
      exact hx.1.not_gt (mem_ball.mp hxp)
    exact disjoint_left.mp (H.disjoint hq hp he) hxq (hsmall p hxp)
  · intro R hR r hr
    have hcut {A : Set E} (hA : Z ⊆ A) : (closedBall 0 R \ ⋃ q ∈ A, ball q (r q)) ⊆ K := by
      intro x hx
      refine ⟨closedBall_subset_closedBall hR.2.le hx.1, ?_⟩
      intro hm
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hm
      exact hx.2 (mem_iUnion₂.mpr ⟨q, hA hq, ball_subset_ball (hr q hq).1.le hxq⟩)
    have hopen {A : Set E} (hA : Z ⊆ A) : (ball 0 R \ ⋃ q ∈ A, closedBall q (r q)) ⊆ K := by
      intro x hx
      apply hcut hA
      refine ⟨ball_subset_closedBall hx.1, ?_⟩
      intro hm
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hm
      exact hx.2 (mem_iUnion₂.mpr ⟨q, hq, ball_subset_closedBall hxq⟩)
    exact ⟨hcut Subset.rfl, hopen Subset.rfl, hcut H.subset, hopen H.subset⟩

end LeanGeometry.Ilmanen1995
