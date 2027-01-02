module

public import LeanGeometry.Ilmanen1995.SmallTangentGraphs

/-! # Combined tangent graph bounds in operator norm

The directional second derivative estimate controls the full iterated operator
norm on the same patch. Using half the tolerance for the original estimates
leaves room for this norm in the sum, even at a fourth independent point.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Set
open scoped ContDiff InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A U : Set E} {x : E} {L : Submodule ℝ E} {H : L → E}

private theorem scaled_secondOpNorm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ)
    {B : X →L[ℝ] X →L[ℝ] E} (hB : ∀ v w : X, s * ‖B v w‖ ≤ δ * ‖v‖ * ‖w‖) :
    s * ‖B‖ ≤ δ := by
  have h : 0 ≤ δ / s := div_nonneg hδ hs.le
  refine (le_div_iff₀' hs).mp (B.opNorm_le_bound h fun v ↦ ?_)
  refine (B v).opNorm_le_bound (mul_nonneg h (norm_nonneg v)) fun w ↦ ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' hs]
  exact hB v w

/-- For every sufficiently small positive scale `s` and every `t ∈ [s/4,s/2]`,
the original graph domain and estimates also support a bound on the full second
derivative and a single sum estimate with four independently chosen points. -/
public theorem HasTangentGraphBounds.eventually_combined_opNorm
    (hH : HasTangentGraphBounds A U x L H) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (s / 4) (s / 2),
      ∃ Ω : Set L, IsOpen Ω ∧ Metric.ball (0 : L) (t / 2) ⊆ Ω ∧ Ω ⊆ Metric.ball 0 t ∧
        (fun a : L ↦ x + (a : E) + H a) '' Ω = A ∩ Metric.ball x t ∧
        A ∩ Metric.ball x t ⊆ U ∧ ContDiffOn ℝ ∞ H Ω ∧ (∀ a ∈ Ω, H a ∈ Lᗮ) ∧
        (∀ a ∈ Ω, ∀ b ∈ Ω, ∀ c ∈ Ω,
          ‖H a‖ / s + ‖fderiv ℝ H b‖ + s * ‖fderiv ℝ H c‖ ^ 2 ≤ η ∧
          ∀ v w : L, s * ‖fderiv ℝ (fderiv ℝ H) c v w‖ ≤ η * ‖v‖ * ‖w‖) ∧
        (∀ d ∈ Ω, s * ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) d) ≤ η) ∧
        ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ c ∈ Ω, ∀ d ∈ Ω,
          ‖H a‖ / s + ‖fderiv ℝ H b‖ + s * ‖fderiv ℝ H c‖ ^ 2 +
            s * ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) d) ≤ η := by
  filter_upwards [self_mem_nhdsWithin, hH.2.2.2 (η / 2) (half_pos hη)] with s hs hscale
  intro t ht
  obtain ⟨Ω, ho, hi, hout, he, hu, hc, hn, hb⟩ := hscale t ht
  have hop (d : L) (hd : d ∈ Ω) :
      s * ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) d) ≤ η / 2 :=
    scaled_secondOpNorm_le hs (half_pos hη).le (hb d hd d hd d hd).2
  have hle := half_le_self hη.le
  refine ⟨Ω, ho, hi, hout, he, hu, hc, hn, ?_, fun d hd ↦ (hop d hd).trans hle, ?_⟩
  · intro a ha b hb' c hc'
    obtain ⟨h₁, h₂⟩ := hb a ha b hb' c hc'
    exact ⟨h₁.trans hle, fun v w ↦ (h₂ v w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (norm_nonneg v)) (norm_nonneg w))⟩
  · intro a ha b hb' c hc' d hd
    exact (add_le_add (hb a ha b hb' c hc').1 (hop d hd)).trans_eq (add_halves η)

end LeanGeometry.Ilmanen1995
