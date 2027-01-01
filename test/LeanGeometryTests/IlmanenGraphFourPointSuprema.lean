module

import LeanGeometry.Ilmanen1995.GraphFourPointSuprema
import LeanGeometry.Ilmanen1995.QuantitativeComponentGraphs
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenGraphFourPointSuprema

open LeanGeometry.Ilmanen1995

assert_no_sorry scaledFourPoint_bddAbove_and_ciSup_le
assert_no_sorry graph_bddAbove_and_ciSup_le_of_fourPoint_le
assert_no_sorry graph_ciSup_le_of_fourPoint_le

-- Check that the bounds support evaluation below each real supremum on a nonempty set.
example {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {H : X → Y} {Ω : Set X} {r η : ℝ}
    (hr : 0 < r) (h : ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ c ∈ Ω, ∀ d ∈ Ω,
      ‖H a‖ / r + ‖fderiv ℝ H b‖ + r * ‖fderiv ℝ H c‖ ^ 2 +
        r * ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) d) ≤ η) (y : Ω) :
    ‖H y‖ ≤ (⨆ x : Ω, ‖H x‖) ∧
    ‖fderiv ℝ H y‖ ≤ (⨆ x : Ω, ‖fderiv ℝ H x‖) ∧
    ‖fderiv ℝ (fderiv ℝ H) y‖ ≤ (⨆ x : Ω, ‖fderiv ℝ (fderiv ℝ H) x‖) := by
  obtain ⟨ha, hb, hd, _⟩ := graph_bddAbove_and_ciSup_le_of_fourPoint_le
    (Ω := Ω) ⟨y, y.property⟩ hr h
  exact ⟨le_ciSup ha y, le_ciSup hb y, le_ciSup hd y⟩

local notation "Plane" => ℝ × ℝ

/-- Apply the new supremum estimate on the open ball from the quantitative graph
bounds, keeping the central height since the graph need not be centered at zero. -/
private theorem quantitativeGraph_ciSup_client
    {g : Plane → ℝ} {y₀ : Plane} {R r₀ C : ℝ}
    (hr₀ : 0 < r₀) (hC : 0 < C) (hR : 0 < R) (hsmall : R ≤ quantitativeSigmaOfHess C * r₀)
    (hg : ContDiffOn ℝ 2 g (Metric.ball y₀ R)) (hzero : fderiv ℝ g y₀ = 0)
    (hhess : ∀ y ∈ Metric.ball y₀ R, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C / r₀) :
    let Ω := Metric.ball y₀ R
    (⨆ x : Ω, ‖g x‖) / r₀ + (⨆ x : Ω, ‖fderiv ℝ g x‖) +
        r₀ * (⨆ x : Ω, ‖fderiv ℝ g x‖) ^ 2 + r₀ * (⨆ x : Ω, ‖fderiv ℝ (fderiv ℝ g) x‖) ≤
      (quantitativeCGrad * R + ‖g y₀‖) / r₀ + quantitativeCGrad +
        r₀ * quantitativeCGrad ^ 2 + C := by
  have hb := quantitativeGraph_gradient_and_height_bounds hr₀ hC hsmall hg hzero hhess
  refine graph_ciSup_le_of_fourPoint_le (H := g) (Metric.nonempty_ball.mpr hR) hr₀ ?_
  intro a ha b hb' c hc d hd
  have haR : ‖a - y₀‖ ≤ R := by
    rw [Metric.mem_ball, dist_eq_norm] at ha
    exact ha.le
  have hheight : ‖g a‖ ≤ quantitativeCGrad * R + ‖g y₀‖ := by
    refine (norm_le_norm_sub_add _ _).trans (add_le_add_left ?_ _)
    rw [Real.norm_eq_abs]
    exact (hb a ha).2.2.1.trans (mul_le_mul_of_nonneg_left haR quantitativeCGrad_bounds.1.le)
  refine add_le_add (add_le_add (add_le_add (div_le_div_of_nonneg_right hheight hr₀.le)
    (hb b hb').2.1) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hb c hc).2.1 2) hr₀.le)) ?_
  exact (le_div_iff₀' hr₀).mp (hhess d hd)

assert_no_sorry quantitativeGraph_ciSup_client

end LeanGeometryTests.IlmanenGraphFourPointSuprema
