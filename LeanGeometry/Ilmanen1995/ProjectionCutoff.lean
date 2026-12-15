module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Smooth cutoff in position and plane coordinates -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A fixed smooth test on positions and ambient linear maps. The
inner radii are strict so the test is locally constant there. -/
@[expose] public def IsProjectionCutoff (Q : A) (ρ δ C : ℝ)
    (χ : E × A → ℝ) : Prop :=
  0 < δ ∧ δ ≤ ρ ∧ 0 ≤ C ∧ ContDiff ℝ 1 χ ∧
  (∀ z, χ z ∈ Icc (0:ℝ) 1) ∧
  (∀ z, χ z ≠ 0 → ‖z.1‖ ≤ 5 ∧ ‖z.2 - Q‖ ≤ ρ) ∧
  (∀ z : E × A, ‖z.1‖ < 4 → ‖z.2 - Q‖ < δ → χ =ᶠ[𝓝 z] fun _ ↦ 1) ∧
  (∀ z : E × A, ‖z.1‖ ≤ 5 → ‖z.2-Q‖ ≤ ρ → ‖fderiv ℝ χ z‖ ≤ C) ∧
  ρ ≤ 1/8 ∧
  ∀ z : E × A, ‖z.1‖ < 4 → ∀ w : E × A, fderiv ℝ χ z w = fderiv ℝ χ z (0,w.2)

/-- The cutoff is smooth even when the second space has only
its given finite-dimensional norm. The cutoff and all constants are independent of
the approximating immersions. -/
public theorem exists_projection_cutoff (Q : A) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/8) :
    ∃ (δ C : ℝ) (χ : E × A → ℝ), IsProjectionCutoff Q ρ δ C χ := by
  let α : ContDiffBump (0:E) := ⟨4,5,by norm_num,by norm_num⟩
  let β : ContDiffBump (1:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  obtain ⟨u,hu,_,hd,_,he⟩ := exists_contDiff_tsupport_subset (n := 1)
    (Metric.ball_mem_nhds Q hρ)
  have hud : ContDiff ℝ 1 u := hd
  have hn : u ⁻¹' Metric.ball 1 β.rIn ∈ 𝓝 Q :=
    hud.continuous.continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (by rw [he]; exact Metric.mem_ball_self β.rIn_pos))
  obtain ⟨d,hd',hsub⟩ := Metric.mem_nhds_iff.mp hn
  let δ := min d ρ
  let χ (z : E × A) := α z.1 * β (u z.2)
  have hχ : ContDiff ℝ 1 χ :=
    ((α.contDiff (n := 1)).comp contDiff_fst).mul
      ((β.contDiff (n := 1)).comp (hud.comp contDiff_snd))
  have hs (z : E × A) (hz : χ z ≠ 0) : ‖z.1‖ ≤ 5 ∧ ‖z.2 - Q‖ ≤ ρ := by
    constructor
    · by_contra! h
      apply hz
      unfold χ
      rw [α.zero_of_le_dist (x := z.1) (by simpa [α] using h.le),zero_mul]
    · have hu' : u z.2 ≠ 0 := by
        intro hz'
        apply hz
        unfold χ
        rw [hz',β.zero_of_le_dist (x := 0) (by norm_num [β]),mul_zero]
      have ht := hu (subset_tsupport u hu')
      exact (by simpa only [Metric.mem_ball,dist_eq_norm] using ht : ‖z.2-Q‖ < ρ).le
  let K := Metric.closedBall (0:E) 5 ×ˢ Metric.closedBall Q ρ
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hχ.continuous_fderiv one_ne_zero).continuousOn
  have hbound (z : E × A) (h1 : ‖z.1‖ ≤ 5) (h2 : ‖z.2-Q‖ ≤ ρ) : ‖fderiv ℝ χ z‖ ≤ C :=
    hC z ⟨by simpa using h1,by rwa [Metric.mem_closedBall,dist_eq_norm]⟩
  refine ⟨δ,C,χ,lt_min hd' hρ,min_le_right _ _,
    (norm_nonneg (fderiv ℝ χ (0,Q))).trans (hbound (0,Q) (by simp) (by simpa using hρ.le)),
    hχ,?_,hs,?_,hbound,hρ',?_⟩
  case refine_3 =>
    intro z hz w
    let L : (E × A) →L[ℝ] (E × A) := (0 : (E × A) →L[ℝ] E).prod (ContinuousLinearMap.snd ℝ E A)
    have ht : z.1 ∈ Metric.ball (0:E) α.rIn := by simpa [α] using hz
    have he : χ =ᶠ[𝓝 z] χ ∘ L := by
      filter_upwards [(α.eventuallyEq_one_of_mem_ball ht).comp_tendsto
        (continuous_fst (Y := A)).continuousAt] with v hv
      change α v.1 = 1 at hv
      change α v.1 * β (u v.2) = α 0 * β (u v.2)
      rw [hv,(α.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self α.rIn_pos)).self_of_nhds]
      rfl
    rw [he.fderiv_eq,fderiv_comp z (hχ.differentiable_one _) L.differentiableAt,L.fderiv]
    rfl
  · intro z
    exact ⟨mul_nonneg α.nonneg β.nonneg,(mul_le_of_le_one_left β.nonneg α.le_one).trans β.le_one⟩
  intro z hz hq
  have ht : z.1 ∈ Metric.ball (0:E) α.rIn := by simpa [α] using hz
  have ht' : u z.2 ∈ Metric.ball (1:ℝ) β.rIn := hsub (by
    rw [Metric.mem_ball,dist_eq_norm]
    exact hq.trans_le (min_le_left _ _))
  have h1 := (α.eventuallyEq_one_of_mem_ball ht).comp_tendsto (continuous_fst (Y := A)).continuousAt
  have h2 := (β.eventuallyEq_one_of_mem_ball ht').comp_tendsto
    (hud.continuous.comp (continuous_snd (X := E))).continuousAt
  filter_upwards [h1,h2] with v hv hv'
  change α v.1 = 1 at hv
  change β (u v.2) = 1 at hv'
  exact (congrArg₂ (· * ·) hv hv').trans (one_mul _)

end LeanGeometry.Ilmanen1995
