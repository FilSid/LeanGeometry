module

public import LeanGeometry.Ilmanen1995.UnitGraphEstimates

/-! # Restriction of a whole sheet to an open subset of its graph ball -/

namespace LeanGeometry.Ilmanen1995

open Set Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z U : Set E} {p : E} {L : Submodule ℝ E} {H : L → E} {r s δ : ℝ}

/-- An open window need not contain the center of the chart. The restricted
graph still parametrizes the whole intersection with the original sheet. -/
public theorem HasGraphEstimateOnBall.restrict_open
    (h : HasGraphEstimateOnBall Z p L H r s δ) (hu : IsOpen U) (hsub : U ⊆ ball p s) :
    ∃ Ω : Set L, IsOpen Ω ∧ Ω ⊆ ball 0 s ∧
      (fun a : L ↦ p + (a : E) + H a) '' Ω = Z ∩ U ∧
      ContDiffOn ℝ ∞ H Ω ∧ (∀ a ∈ Ω, H a ∈ Lᗮ) ∧
      ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ c ∈ Ω, ∀ d ∈ Ω,
        ‖H a‖ / r + ‖fderiv ℝ H b‖ + r * ‖fderiv ℝ H c‖ ^ 2 +
          r * ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) d) ≤ δ := by
  obtain ⟨_, _, _, D, ho, _, hout, he, hc, hn, hb⟩ := h
  let F := fun a : L ↦ p + (a : E) + H a
  have hf : ContinuousOn F D :=
    (continuousOn_const.add L.subtypeL.continuous.continuousOn).add hc.continuousOn
  refine ⟨D ∩ F ⁻¹' U, hf.isOpen_inter_preimage ho hu, inter_subset_left.trans hout,
    ?_, hc.mono inter_subset_left, fun a ha ↦ hn a ha.1,
    fun a ha b hb' c hC d hd ↦ hb a ha.1 b hb'.1 c hC.1 d hd.1⟩
  change F '' (D ∩ F ⁻¹' U) = Z ∩ U
  change F '' D = Z ∩ ball p s at he
  rw [image_inter_preimage, he, inter_assoc, inter_eq_self_of_subset_right hsub]

end LeanGeometry.Ilmanen1995
