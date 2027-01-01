module

public import LeanGeometry.Ilmanen1995.UniformSheetEstimates
import LeanGeometry.Ilmanen1995.SheetGraphRestriction
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The graph domains and suprema on one concentric ball

Ilmanen (1995), p. 23, (23). The normalization radius is the original
radius from (22). Each active sheet is cut by exactly the same concentric
ball, while its tangent plane is based at an actual point of that sheet.
Both the marked measure and its mass split on this ball.
-/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Metric Set
open scoped ContDiff Manifold ENNReal
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ} {ν : Measure E}
    {p : E} {r s δ : ℝ} {m : ℕ} {V : Fin m → Measure (SurfaceVarifoldPoint E)}

/-- On a common ball the mark decomposition, mass decomposition, support
union and the four real suprema concern the very same labels. -/
public theorem HasUniformSheetEstimates.concentric_graphs [BorelSpace E]
    (h : HasUniformSheetEstimates S W θ p r s δ V)
    (hν : surfaceVarifoldMass W = ν) (hr : 0 < r) :
    let U := ball p (s/204800)
    W.restrict (Prod.fst ⁻¹' U) = ∑ j, (V j).restrict (Prod.fst ⁻¹' U) ∧
    ν.restrict U = ∑ j, (surfaceVarifoldMass (V j)).restrict U ∧
    ν.support ∩ U = ⋃ j, (surfaceVarifoldMass (V j)).support ∩ U ∧
    ∀ j, ((surfaceVarifoldMass (V j)).support ∩ U).Nonempty →
      ∃ q ∈ (surfaceVarifoldMass (V j)).support ∩ U,
      ∃ (L : Submodule ℝ E) (H : L → E) (Ω : Set L),
        Module.finrank ℝ L = 2 ∧ H 0 = 0 ∧ fderiv ℝ H 0 = 0 ∧
        IsOpen Ω ∧ Ω.Nonempty ∧ Ω ⊆ ball 0 (s/102400) ∧
        (fun a : L ↦ q + (a : E) + H a) '' Ω = (surfaceVarifoldMass (V j)).support ∩ U ∧
        ContDiffOn ℝ ∞ H Ω ∧ (∀ a ∈ Ω, H a ∈ Lᗮ) ∧
        BddAbove (range fun x : Ω ↦ ‖H x‖) ∧
        BddAbove (range fun x : Ω ↦ ‖fderiv ℝ H x‖) ∧
        BddAbove (range fun x : Ω ↦ ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) x)) ∧
        (⨆ x : Ω, ‖H x‖) / r + (⨆ x : Ω, ‖fderiv ℝ H x‖) +
          r * (⨆ x : Ω, ‖fderiv ℝ H x‖) ^ 2 +
          r * (⨆ x : Ω, ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) x)) ≤ δ := by
  intro U
  subst ν
  have ht : 0 < s/204800 := div_pos h.1.1 (by norm_num)
  have hc := h.1.mono ht (by linarith [h.1.1]) le_rfl
  refine ⟨hc.2.1.restrict, ?_, ?_, ?_⟩
  · ext B hB
    rw [Measure.restrict_apply hB, sum_apply]
    simp only [Measure.restrict_apply hB]
    exact hc.2.1.mass (hB.inter measurableSet_ball) inter_subset_right
  · ext z
    simp only [mem_inter_iff, mem_iUnion]
    exact ⟨fun hz ↦ let ⟨j, hj⟩ := (hc.2.2.2 _ hz.2).1.mp hz.1
                    ⟨j, hj, hz.2⟩,
      fun ⟨j, hj, hu⟩ ↦ ⟨hc.2.1.support_subset j hj, hu⟩⟩
  · intro j ha
    obtain ⟨q, hq, L, H, hg, hsub⟩ := h.active_graph j ha
    obtain ⟨Ω, ho, hout, he, hs, hn, hb⟩ := hg.restrict_open isOpen_ball hsub
    have hΩ : Ω.Nonempty := by
      obtain ⟨a, ha', _⟩ := he.symm.subset hq
      exact ⟨a, ha'⟩
    exact ⟨q, hq, L, H, Ω, hg.1, hg.2.1, hg.2.2.1, ho, hΩ, hout, he, hs, hn,
      graph_bddAbove_and_ciSup_le_of_fourPoint_le hΩ hr hb⟩

/-- Any weaker power up to one, including `1/72` in every codimension,
holds on the same sheets and graph domains. -/
public theorem HasUniformSheetEstimates.rpow {K ε γ : ℝ}
    (h : HasUniformSheetEstimates S W θ p r s (K*ε) V)
    (hK : 0 ≤ K) (hε : ε ∈ Ioc (0:ℝ) 1) (hγ : γ ≤ 1) :
    HasUniformSheetEstimates S W θ p r s (K * ε ^ γ) V := by
  have hle : K * ε ≤ K * ε ^ γ := by
    have he := Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 hγ
    rw [Real.rpow_one] at he
    exact mul_le_mul_of_nonneg_left he hK
  refine ⟨h.1, h.2.1, fun j ↦ ⟨fun q hq ↦ ((h.2.2 j).1 q hq).trans hle, ?_⟩⟩
  intro q hq
  obtain ⟨L, H, hL, hz, hd, Ω, ho, hi, hout, he, hc, hn, hb⟩ := (h.2.2 j).2 q hq
  exact ⟨L, H, hL, hz, hd, Ω, ho, hi, hout, he, hc, hn,
    fun a ha b hb' c hc' d hd' ↦ (hb a ha b hb' c hc' d hd').trans hle⟩

end LeanGeometry.Ilmanen1995
