module

public import LeanGeometry.Ilmanen1995.TangentGraphInverse
import all LeanGeometry.Ilmanen1995.TangentGraphInverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Height, slope and second derivatives about the true tangent plane -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {A : Set E} {x : E} {L : Submodule ℝ E}
    {U : Set E} {p : E →L[ℝ] Plane} {V : Set Plane} {G : Plane → E} {z : Plane}

namespace TangentGraph

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {H : X → E} {C r s : ℝ}

omit [FiniteDimensional ℝ E] in
private theorem gradient_bound (h0 : fderiv ℝ H 0 = 0)
    (hH : ∀ a ∈ Metric.ball (0:X) r,
      ContDiffAt ℝ ∞ H a ∧ ‖fderiv ℝ (fderiv ℝ H) a‖ ≤ C)
    {a : X} (ha : a ∈ Metric.ball (0:X) r) : ‖fderiv ℝ H a‖ ≤ C*‖a‖ := by
  have hp := (norm_nonneg a).trans_lt (mem_ball_zero_iff.mp ha)
  have hh := (convex_ball (0:X) r).norm_image_sub_le_of_norm_fderiv_le
    (f := fderiv ℝ H) (𝕜 := ℝ)
    (fun _ hx ↦ (((hH _ hx).1.fderiv_right (m := 1) (by simp))).differentiableAt_one)
    (fun _ hx ↦ (hH _ hx).2) (Metric.mem_ball_self hp) ha
  simpa only [h0,sub_zero] using hh

omit [FiniteDimensional ℝ E] in
private theorem height_bound (hC : 0 ≤ C) (h0 : fderiv ℝ H 0 = 0) (hz : H 0 = 0)
    (hH : ∀ a ∈ Metric.ball (0:X) r,
      ContDiffAt ℝ ∞ H a ∧ ‖fderiv ℝ (fderiv ℝ H) a‖ ≤ C)
    {a : X} (ha : a ∈ Metric.ball (0:X) r) : ‖H a‖ ≤ C*‖a‖*‖a‖ := by
  have hs : Metric.closedBall (0:X) ‖a‖ ⊆ Metric.ball (0:X) r :=
    Metric.closedBall_subset_ball (mem_ball_zero_iff.mp ha)
  have hh := (convex_closedBall (0:X) ‖a‖).norm_image_sub_le_of_norm_fderiv_le
    (f := H) (𝕜 := ℝ)
    (fun _ hx ↦ ((hH _ (hs hx)).1.differentiableAt (by simp)))
    (fun _ hx ↦ (gradient_bound h0 hH (hs hx)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hC))
    (Metric.mem_closedBall_self (norm_nonneg _))
    (show a ∈ Metric.closedBall (0:X) ‖a‖ by simp)
  simpa only [hz,sub_zero] using hh

omit [FiniteDimensional ℝ E] in
private theorem local_bound (hc : ContDiffAt ℝ ∞ H 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ a in 𝓝 (0:X), ‖fderiv ℝ (fderiv ℝ H) a‖ ≤ C := by
  have hh := (hc.fderiv_right (m := ∞) (by simp)).fderiv_right (m := 0) (by simp)
  refine ⟨‖fderiv ℝ (fderiv ℝ H) 0‖ + 1,le_add_of_nonneg_left (ContinuousLinearMap.opNorm_nonneg _),?_⟩
  exact hh.continuousAt.norm.eventually (ge_mem_nhds (by simp))

omit [FiniteDimensional ℝ E] in
private theorem second_bound {a : X} (hh : ‖fderiv ℝ (fderiv ℝ H) a‖ ≤ C) (v w : X) :
    ‖fderiv ℝ (fderiv ℝ H) a v w‖ ≤ C*‖v‖*‖w‖ := by
  refine ((fderiv ℝ (fderiv ℝ H) a v).le_opNorm w).trans (mul_le_mul_of_nonneg_right ?_
    (norm_nonneg _))
  exact ((fderiv ℝ (fderiv ℝ H) a).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

private theorem local_tangent_bounds (h : IsProjectedSurfaceChart A U p V G)
    (hc : ContDiffOn ℝ ∞ G V) (hx : x ∈ A ∩ U)
    (hl : L = LinearMap.range (fderiv ℝ G (p x)).toLinearMap) :
    ∃ (H : L → E) (C R : ℝ), 1 ≤ C ∧ 0 < R ∧ H 0 = 0 ∧ fderiv ℝ H 0 = 0 ∧
      (∀ a ∈ Metric.ball (0:L) R,
        H a ∈ Lᗮ ∧ ContDiffAt ℝ ∞ H a ∧ x + (a:E) + H a ∈ A ∩ U ∧
        ‖H a‖ ≤ C*‖a‖*‖a‖ ∧ ‖fderiv ℝ H a‖ ≤ C*‖a‖ ∧
        ∀ v w : L, ‖fderiv ℝ (fderiv ℝ H) a v w‖ ≤ C*‖v‖*‖w‖) ∧
      ∀ y ∈ A ∩ Metric.ball x R,
        let a := L.orthogonalProjectionOnto (y-x)
        x + (a:E) + H a = y := by
  obtain ⟨F,h0,hD,hf,hi⟩ := inverse_height h hc hx hl
  obtain ⟨C,hC,hh⟩ := local_bound hf.self_of_nhds.2.1
  obtain ⟨r,hr,h₁⟩ := Metric.eventually_nhds_iff.mp (hf.and hh)
  obtain ⟨s,hs,h₂⟩ := Metric.eventually_nhds_iff.mp hi
  have hb := fun a ha ↦ And.intro (@h₁ a ha).1.2.1 (@h₁ a ha).2
  refine ⟨F,C,min r s,hC,lt_min hr hs,h0,hD,?_,fun y hy ↦
    @h₂ y (Metric.ball_subset_ball (min_le_right _ _) hy.2) hy.1⟩
  intro a ha
  have ha' := Metric.ball_subset_ball (min_le_left _ _) ha
  have hfa := (@h₁ a ha').1
  refine ⟨hfa.1,hfa.2.1,hfa.2.2,height_bound (zero_le_one.trans hC) hD h0 hb ha',
    gradient_bound hD hb ha',?_⟩
  exact second_bound (H := F) (a := a) (@h₁ a ha').2

end TangentGraph

end LeanGeometry.Ilmanen1995
