module

public import LeanGeometry.Ilmanen1995.ExcisedMaterialSequence
import Mathlib.Tactic.Linarith

/-! # Nested excised windows in Ilmanen (1995), Theorem 1(iii), pp. 24–25

Pulling the windows back to a fixed proper limit map gives an exhaustion
by relatively compact open sets. No comparison between material maps is needed.
-/

namespace LeanGeometry.Ilmanen1995.IsExcisedMaterialSequence

open Filter Metric Set
open scoped ContDiff

local notation "Plane" => ℝ × ℝ

variable {M X E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [TopologicalSpace X] [ChartedSpace Plane X] [NormedAddCommGroup E]
    {Q : Set E} {cap : E → ℝ} {H : ℕ → M → E} {f : X → E} {R : ℕ → ℝ}
    {r : ℕ → E → ℝ} {K : ℕ → CompactSmoothSubsurface M ∞}

/-- The ambient windows exhaust the complement of the concentration set.
Strict motion of both kinds of radii places each closure inside every later window. -/
public theorem ambient_window_exhaustion (h : IsExcisedMaterialSequence Q cap H f R r K) :
    let W := fun n ↦ ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
    (∀ n, IsOpen (W n)) ∧ (∀ n m, n < m → closure (W n) ⊆ W m) ∧
      (∀ n, W n ⊆ Qᶜ) ∧ Monotone W ∧ (⋃ n, W n) = Qᶜ := by
  intro W
  have ho (n : ℕ) : IsOpen (W n) := by
    obtain ⟨a, b, δ, A, hb, hR, hr, _⟩ := h.cuts n
    have hout : ball (0 : E) (R n) ⊆ closedBall 0 b :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall hR.2.le)
    unfold W
    rw [hb.sdiff_biUnion hout (U := fun q ↦ closedBall q (r n q))
      (fun q hq ↦ closedBall_subset_closedBall (by linarith only [hb.width_pos, (hr q hq).2]))]
    exact isOpen_ball.sdiff (hb.finite.isClosed_biUnion fun _ _ ↦ isClosed_closedBall)
  have hn (n m : ℕ) (hnm : n < m) : closure (W n) ⊆ W m := by
    intro x hx
    have hout : W n ⊆ closedBall 0 (R n) := fun _ hy ↦ ball_subset_closedBall hy.1
    refine ⟨closedBall_subset_ball (h.outer_mono hnm)
      (closure_minimal hout isClosed_closedBall hx), ?_⟩
    intro hxQ
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hxQ
    have hin : W n ⊆ (ball q (r n q))ᶜ := fun _ hy hyq ↦
      hy.2 (mem_iUnion₂.mpr ⟨q, hq, ball_subset_closedBall hyq⟩)
    exact closure_minimal hin isOpen_ball.isClosed_compl hx
      (closedBall_subset_ball ((h.inner q hq).2.1 hnm) hxq)
  have hs (n : ℕ) : W n ⊆ Qᶜ := fun x hx hq ↦
    hx.2 (mem_iUnion₂.mpr ⟨x, hq, mem_closedBall_self ((h.inner x hq).1 n).le⟩)
  refine ⟨ho, hn, hs, monotone_nat_of_le_succ fun n ↦
    subset_closure.trans (hn n (n + 1) (Nat.lt_succ_self n)), ?_⟩
  refine Subset.antisymm (iUnion_subset hs) ?_
  intro x hx
  obtain ⟨n, hn'⟩ := (h.exhausts {x} isCompact_singleton (singleton_subset_iff.mpr hx)).exists
  exact mem_iUnion.mpr ⟨n, hn' (mem_singleton x)⟩

/-- The ambient exhaustion and its relatively compact pullback under the proper limit map.
Every compact subset away from the exceptional fibers lies in all sufficiently late stages. -/
public theorem window_exhaustion [ProperSpace E] (h : IsExcisedMaterialSequence Q cap H f R r K)
    (hf : IsProperMap f) :
    let W := fun n ↦ ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
    let V := fun n ↦ f ⁻¹' W n
    (∀ n, IsOpen (W n)) ∧ (∀ n m, n < m → closure (W n) ⊆ W m) ∧
      (∀ n, W n ⊆ Qᶜ) ∧ Monotone W ∧ (⋃ n, W n) = Qᶜ ∧
      (∀ n, IsOpen (V n)) ∧ (∀ n, IsCompact (closure (V n))) ∧
      (∀ n m, n < m → closure (V n) ⊆ V m) ∧ Monotone V ∧ (⋃ n, V n) = f ⁻¹' Qᶜ ∧
      ∀ L : Set X, IsCompact L → L ⊆ f ⁻¹' Qᶜ → ∀ᶠ n in atTop, L ⊆ V n := by
  intro W V
  obtain ⟨ho, hn, hs, hm, hu⟩ := h.ambient_window_exhaustion
  refine ⟨ho, hn, hs, hm, hu, fun n ↦ (ho n).preimage hf.continuous, ?_,
    fun n m hnm ↦ (hf.continuous.closure_preimage_subset (W n)).trans
      (preimage_mono (hn n m hnm)), fun _ _ hnm ↦ preimage_mono (hm hnm), ?_, ?_⟩
  · intro n
    refine (hf.isCompact_preimage (isCompact_closedBall (0 : E) (R n))).of_isClosed_subset
      isClosed_closure (closure_minimal ?_ (isClosed_closedBall.preimage hf.continuous))
    exact fun _ hx ↦ ball_subset_closedBall hx.1
  · unfold V
    rw [← preimage_iUnion, hu]
  · intro L hL hsub
    exact (h.exhausts (f '' L) (hL.image hf.continuous)
      (image_subset_iff.mpr hsub)).mono fun _ hi ↦ image_subset_iff.mp hi

end LeanGeometry.Ilmanen1995.IsExcisedMaterialSequence
