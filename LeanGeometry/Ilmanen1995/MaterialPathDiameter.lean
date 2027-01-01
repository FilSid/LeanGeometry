module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

/-! # Material endpoint distance with exceptional balls

For the disk replacement in Ilmanen (1995), §4, p. 24. Before the first
exceptional ball is reached, use the velocity bound. Skip to the last
visit to that ball and delete it before continuing. Only the tail uses
induction, so no diameter is ever charged twice, even for overlapping balls.
-/

namespace LeanGeometry.Ilmanen1995

open Metric Set
open scoped NNReal

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : Finset ι} {c : ι → E} {s : ι → ℝ} {D a b : ℝ}

private theorem dist_endpoints_le_of_speed (hab : a ≤ b) (hD : 0 ≤ D)
    (hf : ContinuousOn f (Icc a b))
    (hv : ∀ u ∈ Ioo a b, DifferentiableAt ℝ f u ∧ ‖deriv f u‖ ≤ D) :
    dist (f a) (f b) ≤ D * (b - a) := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  have hl : LipschitzOnWith (⟨D, hD⟩ : ℝ≥0) f (Ioo a b) :=
    (convex_Ioo a b).lipschitzOnWith_of_nnNorm_deriv_le
      (fun u hu ↦ (hv u hu).1) (fun u hu ↦ (hv u hu).2)
  have hc : LipschitzOnWith (⟨D, hD⟩ : ℝ≥0) f (Icc a b) := by
    rw [← closure_Ioo h.ne] at hf ⊢
    exact hl.closure hf
  rw [dist_comm]
  have hd : dist (f b) (f a) ≤ D * dist b a :=
    hc.dist_le_mul b (right_mem_Icc.mpr h.le) a (left_mem_Icc.mpr h.le)
  rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h.le)] at hd

private theorem dist_endpoints_le_of_speed_off_closedBalls (hab : a ≤ b) (hD : 0 ≤ D)
    (hf : ContinuousOn f (Icc a b)) (hs : ∀ i ∈ t, 0 ≤ s i)
    (hv : ∀ u ∈ Ioo a b, (∀ i ∈ t, f u ∉ closedBall (c i) (s i)) →
      DifferentiableAt ℝ f u ∧ ‖deriv f u‖ ≤ D) :
    dist (f a) (f b) ≤ D * (b - a) + ∑ i ∈ t, 2 * s i := by
  classical
  induction t using Finset.strongInductionOn generalizing a with
  | _ t ih =>
    let B := ⋃ i ∈ t, closedBall (c i) (s i)
    have hc (U : Set E) (hU : IsClosed U) : IsCompact (Icc a b ∩ f ⁻¹' U) :=
      isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc hU)
        inter_subset_left
    by_cases h : (Icc a b ∩ f ⁻¹' B).Nonempty
    · obtain ⟨x, ⟨hx, hxB⟩, hfirst⟩ :=
        (hc B (isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall)).exists_isLeast h
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (show f x ∈ B from hxB)
      obtain ⟨y, ⟨hy, hyi⟩, hlast⟩ :=
        (hc (closedBall (c i) (s i)) isClosed_closedBall).exists_isGreatest ⟨x, hx, hxi⟩
      have hxy : x ≤ y := hlast ⟨hx, hxi⟩
      have hpre : dist (f a) (f x) ≤ D * (x - a) := by
        refine dist_endpoints_le_of_speed hx.1 hD (hf.mono (Icc_subset_Icc_right hx.2)) ?_
        intro u hu
        have hu' : u ∈ Ioo a b := ⟨hu.1, hu.2.trans_le hx.2⟩
        exact hv u hu' fun j hj hju ↦ hu.2.not_ge
          (hfirst ⟨Ioo_subset_Icc_self hu', mem_iUnion₂.mpr ⟨j, hj, hju⟩⟩)
      have hskip : dist (f x) (f y) ≤ 2 * s i := by
        rw [two_mul]
        exact (dist_triangle_right _ _ (c i)).trans
          (add_le_add (mem_closedBall.mp hxi) (mem_closedBall.mp hyi))
      have htail : dist (f y) (f b) ≤ D * (b - y) + ∑ j ∈ t.erase i, 2 * s j := by
        refine ih (t.erase i) (Finset.erase_ssubset hi) hy.2
          (hf.mono (Icc_subset_Icc_left hy.1)) (fun j hj ↦ hs j (Finset.mem_of_mem_erase hj)) ?_
        intro u hu hout
        have hu' : u ∈ Ioo a b := ⟨hy.1.trans_lt hu.1, hu.2⟩
        apply hv u hu'
        intro j hj hju
        by_cases hji : j = i
        · subst j
          exact hu.1.not_ge (hlast ⟨Ioo_subset_Icc_self hu', hju⟩)
        exact hout j (Finset.mem_erase.mpr ⟨hji, hj⟩) hju
      rw [← t.add_sum_erase (fun j ↦ 2 * s j) hi]
      refine (dist_triangle4 (f a) (f x) (f y) (f b)).trans ?_
      linarith only [hpre, hskip, htail, mul_le_mul_of_nonneg_left hxy hD]
    · refine le_add_of_le_of_nonneg (dist_endpoints_le_of_speed hab hD hf ?_)
        (Finset.sum_nonneg fun i hi ↦ mul_nonneg zero_le_two (hs i hi))
      intro u hu
      exact hv u hu fun i hi hui ↦ h ⟨u, Ioo_subset_Icc_self hu, mem_iUnion₂.mpr ⟨i, hi, hui⟩⟩

/-- A unit-time path pays the speed bound plus each exceptional diameter once.
It suffices to control the velocity outside the **closed** balls. -/
public theorem dist_le_of_speed_off_closedBalls (hD : 0 ≤ D)
    (hf : ContinuousOn f (Icc 0 1)) (hs : ∀ i ∈ t, 0 ≤ s i)
    (hv : ∀ u ∈ Ioo (0 : ℝ) 1, (∀ i ∈ t, f u ∉ closedBall (c i) (s i)) →
      DifferentiableAt ℝ f u ∧ ‖deriv f u‖ ≤ D) :
    dist (f 0) (f 1) ≤ D + ∑ i ∈ t, 2 * s i := by
  simpa only [sub_zero, mul_one] using
    dist_endpoints_le_of_speed_off_closedBalls zero_le_one hD hf hs hv

/-- Open exceptional balls, with no regularity required inside them beyond continuity. -/
public theorem dist_le_of_speed_off_balls (hD : 0 ≤ D)
    (hf : ContinuousOn f (Icc 0 1)) (hs : ∀ i ∈ t, 0 ≤ s i)
    (hv : ∀ u ∈ Ioo (0 : ℝ) 1, (∀ i ∈ t, f u ∉ ball (c i) (s i)) →
      DifferentiableAt ℝ f u ∧ ‖deriv f u‖ ≤ D) :
    dist (f 0) (f 1) ≤ D + ∑ i ∈ t, 2 * s i :=
  dist_le_of_speed_off_closedBalls (c := c) hD hf hs fun u hu hout ↦
    hv u hu fun i hi h ↦ hout i hi (ball_subset_closedBall h)

/-- Apply the velocity comparison along a short atlas path. Take `f = F ∘ γ`
for the material position and `g = G ∘ γ` for the atlas immersion. -/
public theorem dist_le_of_material_path_velocity {g : ℝ → E} {ρ d : ℝ}
    (hρ : ρ ≤ 1 / 2) (hd : 0 ≤ d) (hf : ContinuousOn f (Icc 0 1))
    (hs : ∀ i ∈ t, 0 ≤ s i) (hg : ∀ u ∈ Ioo (0 : ℝ) 1, ‖deriv g u‖ ≤ d)
    (hv : ∀ u ∈ Ioo (0 : ℝ) 1, (∀ i ∈ t, f u ∉ closedBall (c i) (s i)) →
      DifferentiableAt ℝ f u ∧ ‖deriv f u - deriv g u‖ ≤ 2 * ρ * d) :
    dist (f 0) (f 1) ≤ 2 * d + ∑ i ∈ t, 2 * s i := by
  refine dist_le_of_speed_off_closedBalls (c := c) (mul_nonneg zero_le_two hd) hf hs ?_
  intro u hu hout
  obtain ⟨hdf, he⟩ := hv u hu hout
  refine ⟨hdf, ?_⟩
  linarith only [he, hg u hu, norm_sub_norm_le (deriv f u) (deriv g u),
    mul_le_mul_of_nonneg_right hρ hd]

end LeanGeometry.Ilmanen1995
