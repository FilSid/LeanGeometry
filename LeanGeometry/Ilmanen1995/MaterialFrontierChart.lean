module

public import LeanGeometry.Ilmanen1995.ExcisedMaterialSequence
import LeanGeometry.Ilmanen1995.RegularCut
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Tactic.Linarith

/-! # Smooth frontier of the open material cuts

For Theorem 1(iii) of Ilmanen (1995), pp. 21 and 24–25, construct half-plane
charts in the original parameter surface. The buffer isolates a single
spherical level at each frontier point, even for infinitely many punctures.
-/

namespace LeanGeometry.Ilmanen1995

open Metric Set
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M N E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [TopologicalSpace N] [ChartedSpace Plane N] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} {cap : E → ℝ} {H : ℕ → M → E} {f : N → E}
    {R : ℕ → ℝ} {r : ℕ → E → ℝ} {K : ℕ → CompactSmoothSubsurface M ∞}

/-- Squared distance increases into the cut at an inner sphere and decreases
into it at the outer sphere. Use the sign giving an inward first coordinate. -/
private theorem IsExcisedMaterialSequence.exists_frontier_function
    (h : IsExcisedMaterialSequence Q cap H f R r K) (n : ℕ)
    (hH : ContMDiff IP 𝓘(ℝ, E) ∞ (H n)) :
    let Y := H n ⁻¹' (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q))
    ∀ p ∈ frontier Y, ∃ (V : Set M) (g : M → ℝ), IsOpen V ∧ p ∈ V ∧
      ContMDiff IP IR ∞ g ∧ mvfderiv IP g p ≠ 0 ∧ ∀ x ∈ V, x ∈ Y ↔ g p < g x := by
  intro Y p hp
  obtain ⟨a, b, δ, A, B, hR, hr, hreg⟩ := h.cuts n
  have hsmall (q) (hq : q ∈ Q) : closedBall q (r n q) ⊆ ball q (4 * δ) :=
    closedBall_subset_ball (by linarith only [B.width_pos, (hr q hq).2])
  have hY : Y = H n ⁻¹' (ball 0 (R n) \ ⋃ q ∈ A, closedBall q (r n q)) :=
    congrArg (preimage (H n)) (B.sdiff_biUnion
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hR.2.le))
      (fun q hq ↦ (hsmall q hq).trans ball_subset_closedBall))
  have ho : IsOpen Y := by
    rw [hY]
    exact (isOpen_ball.sdiff (B.finite.isClosed_biUnion fun _ _ ↦ isClosed_closedBall)).preimage
      hH.continuous
  have hp' : p ∉ Y := ho.interior_eq ▸ hp.2
  rw [hY, mem_preimage] at hp'
  have hρ (q : E) : ContMDiff IP IR ∞ (fun z ↦ dist (H n z) q ^ 2) := by
    simp only [dist_eq_norm]
    exact ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contMDiff.comp hH
  by_cases hpR : H n p ∈ ball (0 : E) (R n)
  · obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (by_contradiction fun hn ↦ hp' ⟨hpR, hn⟩)
    have hle : r n q ≤ dist (H n p) q := by
      refine closure_minimal (s := Y) (t := {z | r n q ≤ dist (H n z) q}) ?_
        (isClosed_le continuous_const (hH.continuous.dist continuous_const)) hp.1
      rw [hY]
      exact fun _ hx ↦ le_of_not_gt fun hl ↦
        hx.2 (mem_iUnion₂.mpr ⟨q, hq, mem_closedBall.mpr hl.le⟩)
    have heq := le_antisymm (mem_closedBall.mp hpq) hle
    refine ⟨H n ⁻¹' ball q (4 * δ), _, isOpen_ball.preimage hH.continuous,
      hsmall q (B.subset hq) hpq, hρ q,
      (hreg q (r n q) (Or.inr ⟨hq, rfl⟩)).1 p (congrArg (· ^ 2) heq), ?_⟩
    intro x hx
    rw [hY, mem_preimage, heq, sq_lt_sq₀ ((h.inner q (B.subset hq)).1 n).le dist_nonneg]
    refine ⟨fun hm ↦ lt_of_not_ge fun hl ↦
      hm.2 (mem_iUnion₂.mpr ⟨q, hq, mem_closedBall.mpr hl⟩), fun hl ↦ ?_⟩
    have hx4 : H n x ∈ closedBall q (4 * δ) := ball_subset_closedBall hx
    refine ⟨ball_subset_ball hR.1.le (B.inside q hq hx4), ?_⟩
    intro hm
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp hm
    by_cases hqw : q = w
    · subst w
      exact hl.not_ge (mem_closedBall.mp hxw)
    · exact disjoint_left.mp (B.disjoint hq hw hqw) hx4
        (ball_subset_closedBall (hsmall w (B.subset hw) hxw))
  · have hle : H n p ∈ closedBall (0 : E) (R n) :=
      closure_minimal (s := Y) (t := H n ⁻¹' closedBall 0 (R n))
        (fun _ hx ↦ ball_subset_closedBall hx.1) (isClosed_closedBall.preimage hH.continuous) hp.1
    have heq := le_antisymm (mem_closedBall.mp hle) (not_lt.mp (mt mem_ball.mpr hpR))
    refine ⟨{z | a < dist (H n z) 0}, -(fun z ↦ dist (H n z) 0 ^ 2),
      isOpen_lt continuous_const (hH.continuous.dist continuous_const), hR.1.trans_eq heq.symm,
      contDiff_neg.contMDiff.comp (hρ 0), ?_, ?_⟩
    · rw [mvfderiv_neg]
      exact neg_ne_zero.mpr ((hreg 0 (R n) (Or.inl ⟨rfl, rfl⟩)).1 p (congrArg (· ^ 2) heq))
    intro x hx
    rw [hY, mem_preimage, Pi.neg_apply, Pi.neg_apply, neg_lt_neg_iff, heq,
      sq_lt_sq₀ dist_nonneg (h.outer_pos n).le]
    refine ⟨fun hm ↦ mem_ball.mp hm.1, fun hl ↦ ⟨mem_ball.mpr hl, ?_⟩⟩
    intro hm
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hm
    have ha : a < dist (H n x) 0 := hx
    exact ha.not_ge (mem_ball.mp (B.inside q hq
      (ball_subset_closedBall (hsmall q (B.subset hq) hxq)))).le

/-- Every frontier point of the actual open material cut admits smooth
coordinates centered there, taking the cut to the positive half-plane,
its closure to the closed half-plane and its frontier to the zero line. -/
public theorem IsExcisedMaterialSequence.exists_frontier_chart [IsManifold IP ∞ M]
    (h : IsExcisedMaterialSequence Q cap H f R r K)
    (hH : ∀ n, ContMDiff IP 𝓘(ℝ, E) ∞ (H n)) (n : ℕ) :
    let Y := H n ⁻¹' (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q))
    ∀ p ∈ frontier Y, ∃ e : OpenPartialHomeomorph M Plane, p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn IP IP ∞ e e.source ∧ ContMDiffOn IP IP ∞ e.symm e.target ∧
      ∀ x ∈ e.source, (x ∈ Y ↔ 0 < (e x).1) ∧ (x ∈ closure Y ↔ 0 ≤ (e x).1) ∧
        (x ∈ frontier Y ↔ (e x).1 = 0) := by
  intro Y p hp
  obtain ⟨V, g, hV, hpV, hg, hdg, hY⟩ := h.exists_frontier_function n (hH n) p hp
  obtain ⟨c, hpc, hcV, hc, hci, hcg⟩ := exists_manifold_regular_product_chart
    (by simp) hV hg.contMDiffOn hpV hdg
  let e := c.transHomeomorph (Homeomorph.subRight (c p))
  refine ⟨e, hpc, sub_self (c p), ?_, ?_, ?_⟩
  · exact (contDiff_id.sub (contDiff_const (c := c p))).contMDiff.comp_contMDiffOn hc
  · have hi : ContMDiff IP IP ∞ (fun z ↦ z + c p) :=
      (contDiff_id.add contDiff_const).contMDiff
    exact hci.comp hi.contMDiffOn (fun _ hx ↦ hx)
  have him : e.IsImage Y (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
    intro x hx
    change ((0 < (c x).1 - (c p).1) ∧ (e x).2 ∈ (univ : Set ℝ)) ↔ x ∈ Y
    rw [and_iff_left (mem_univ _), sub_pos, hcg x hx, hcg p hpc, hY x (hcV hx)]
  intro x hx
  refine ⟨(him hx).symm.trans (and_iff_left (mem_univ _)), ?_, ?_⟩
  · simpa only [closure_prod_eq, closure_Ioi, closure_univ, mem_prod, mem_Ici, mem_univ,
      and_true] using (him.closure hx).symm
  · rw [@eq_comm _ (e x).1 0]
    simpa only [frontier, closure_prod_eq, closure_Ioi, closure_univ, interior_prod_eq,
      isOpen_Ioi.interior_eq, interior_univ, mem_sdiff, mem_prod, mem_Ici, mem_Ioi, mem_univ,
      and_true, not_lt, le_antisymm_iff] using (him.frontier hx).symm

end LeanGeometry.Ilmanen1995
