module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Buffered radii for the excised slices in Ilmanen (1995), Theorem 1(iii)

The choices on pp. 24–25 require room to vary the radii before imposing transversality
and avoiding bad disks. Local finiteness alone gives such room, even for an infinite
concentration set. The caps can be the radii of punctured neighborhoods at the ends.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- Every outer radius in `[a,b]` sees exactly the centers in `F`. The inner radii can
vary independently up to `δ`, with room to enlarge each closed ball by a factor of four. -/
public structure ExcisedSliceBuffer (Q : Set E) (cap : E → ℝ) (F : Set E) (a b δ : ℝ) : Prop where
  a_pos : 0 < a
  lt : a < b
  width_pos : 0 < δ
  finite : F.Finite
  subset : F ⊆ Q
  below : ∀ q ∈ F, 4 * δ < cap q
  inside : ∀ q ∈ F, closedBall q (4 * δ) ⊆ ball 0 a
  disjoint : F.PairwiseDisjoint fun q ↦ closedBall q (4 * δ)
  outside : ∀ q ∈ Q, q ∉ F → Disjoint (closedBall q (4 * δ)) (closedBall 0 b)

/-- Choose an interval beyond any prescribed outer bound and inner widths below any
positive tolerance. Neither the final outer radius nor the individual inner radii
need to be selected at this stage. -/
public theorem exists_excisedSliceBuffer {Q : Set E}
    (hfin : ∀ R : ℝ, 0 ≤ R → (Q ∩ closedBall 0 R).Finite)
    {cap : E → ℝ} (hcap : ∀ q ∈ Q, 0 < cap q) (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (a b δ : ℝ) (F : Set E), L < a ∧ 4 * δ < η ∧ ExcisedSliceBuffer Q cap F a b δ := by
  let A := max L 0
  have hA : 0 ≤ A := le_max_right _ _
  let F := Q ∩ closedBall 0 A
  have hf : F.Finite := hfin A hA
  have hsmall {r : ℝ} (hr : 0 < r) : ∀ᶠ δ : ℝ in 𝓝[>] 0, 10 * δ < r := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < r / 10 by positivity)] with δ hδ
    linarith only [hδ.2]
  have hc : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ q ∈ F, 10 * δ < cap q :=
    (eventually_all_finite hf).mpr fun q hq ↦ hsmall (hcap q hq.1)
  have hd : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ q ∈ F, ∀ p ∈ F, q ≠ p → 10 * δ < dist q p := by
    refine (eventually_all_finite hf).mpr fun q _ ↦ (eventually_all_finite hf).mpr fun p _ ↦ ?_
    by_cases h : q = p
    · exact Eventually.of_forall fun _ hne ↦ (hne h).elim
    · exact (hsmall (dist_pos.mpr h)).mono fun _ hlt _ ↦ hlt
  -- Only the centers at distance at most one beyond A can constrain the outer interval.
  have ho : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ q ∈ (Q ∩ closedBall 0 (A + 1)) \ F,
      10 * δ < dist q 0 - A := by
    refine (eventually_all_finite (hfin (A + 1) (by positivity)).sdiff).mpr fun q hq ↦ ?_
    exact hsmall (sub_pos.mpr (lt_of_not_ge fun h ↦ hq.2 ⟨hq.1.1, mem_closedBall.mpr h⟩))
  obtain ⟨δ,hδ,hη',h1,hc',hd',ho'⟩ := (eventually_mem_nhdsWithin.and
    ((hsmall hη).and ((hsmall zero_lt_one).and (hc.and (hd.and ho))))).exists
  change 0 < δ at hδ
  refine ⟨A + 5 * δ, A + 6 * δ, δ, F, ?_, ?_, ?_, ?_, hδ, hf, inter_subset_left,
    ?_, ?_, ?_, ?_⟩
  · linarith only [show L ≤ A from le_max_left _ _, hδ]
  · linarith only [hη', hδ]
  · positivity
  · linarith only [hδ]
  · intro q hq
    linarith only [hc' q hq, hδ]
  · intro q hq
    exact closedBall_subset_ball' (by linarith only [mem_closedBall.mp hq.2, hδ])
  · intro q hq p hp hne
    exact closedBall_disjoint_closedBall (by linarith only [hd' q hq p hp hne, hδ])
  · intro q hq hq'
    apply closedBall_disjoint_closedBall
    by_cases h : dist q 0 ≤ A + 1
    · linarith only [ho' q ⟨⟨hq,mem_closedBall.mpr h⟩,hq'⟩]
    · linarith only [h, h1]

namespace ExcisedSliceBuffer

variable {Q F : Set E} {cap r : E → ℝ} {a b δ R : ℝ}
    (h : ExcisedSliceBuffer Q cap F a b δ)

include h

/-- The finite family is independent of the choice of the outer radius. -/
public theorem inter_closedBall_eq (hR : R ∈ Icc a b) : Q ∩ closedBall 0 R = F := by
  have hδ : 0 ≤ 4 * δ := mul_nonneg (by norm_num) h.width_pos.le
  refine Subset.antisymm (fun q hq ↦ ?_) (fun q hq ↦ ⟨h.subset hq, ?_⟩)
  · by_contra hq'
    exact disjoint_left.mp (h.outside q hq.1 hq') (mem_closedBall_self hδ)
      (closedBall_subset_closedBall hR.2 hq.2)
  · exact ball_subset_closedBall (ball_subset_ball hR.1 (h.inside q hq (mem_closedBall_self hδ)))

/-- No concentration point lies on any of the possible outer spheres. -/
public theorem disjoint_norm_image : Disjoint (Icc a b) ((fun q : E ↦ ‖q‖) '' Q) := by
  refine disjoint_left.mpr ?_
  rintro _ hR ⟨q,hq,rfl⟩
  have hqF : q ∈ F := by
    rw [← h.inter_closedBall_eq hR]
    exact ⟨hq, mem_closedBall.mpr (dist_zero_right q).le⟩
  have hδ : 0 ≤ 4 * δ := mul_nonneg (by norm_num) h.width_pos.le
  have hlt := mem_ball.mp (h.inside q hqF (mem_closedBall_self hδ))
  rw [dist_zero_right] at hlt
  exact hlt.not_ge hR.1

/-- Disjointness persists for independent inner choices with fourfold enlargements. -/
public theorem pairwiseDisjoint (hr : ∀ q ∈ F, r q ≤ δ) :
    F.PairwiseDisjoint fun q ↦ closedBall q (4 * r q) :=
  h.disjoint.mono_on fun q hq ↦
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (hr q hq) (by norm_num))

/-- On the closed cut the whole union reduces exactly to the finite family.
This works for closed excisions, open excisions and their boundary spheres. -/
public theorem biUnion_inter_closedBall (hR : R ∈ Icc a b)
    {U : E → Set E} (hU : ∀ q ∈ Q, U q ⊆ closedBall q (4 * δ)) :
    (⋃ q ∈ Q, U q) ∩ closedBall 0 R = ⋃ q ∈ F, U q := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx,hxR⟩
    obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion₂.mpr ⟨q,?_,hxq⟩
    by_contra hq'
    exact disjoint_left.mp (h.outside q hq hq') (hU q hq hxq)
      (closedBall_subset_closedBall hR.2 hxR)
  · intro x hx
    obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hx
    exact ⟨mem_iUnion₂.mpr ⟨q,h.subset hq,hxq⟩, ball_subset_closedBall
      (ball_subset_ball hR.1 (h.inside q hq (hU q (h.subset hq) hxq)))⟩

/-- The same finite family suffices for excision in any subset of the closed cut,
in particular for the open outer ball of Theorem 1(iii). -/
public theorem sdiff_biUnion {K : Set E} (hK : K ⊆ closedBall 0 b)
    {U : E → Set E} (hU : ∀ q ∈ Q, U q ⊆ closedBall q (4 * δ)) :
    K \ (⋃ q ∈ Q, U q) = K \ (⋃ q ∈ F, U q) := by
  rw [← h.biUnion_inter_closedBall (right_mem_Icc.mpr h.lt.le) hU]
  exact Subset.antisymm (fun _ hx ↦ ⟨hx.1, fun h' ↦ hx.2 h'.1⟩)
    (fun _ hx ↦ ⟨hx.1, fun h' ↦ hx.2 ⟨h', hK hx.1⟩⟩)

end ExcisedSliceBuffer

end LeanGeometry.Ilmanen1995
