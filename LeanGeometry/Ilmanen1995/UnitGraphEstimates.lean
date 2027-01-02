module

public import LeanGeometry.Ilmanen1995.GraphFourPointSuprema
public import LeanGeometry.Ilmanen1995.TangentGraphOpNorm
public import LeanGeometry.Ilmanen1995.UnitComponentSmoothGraphs
public import LeanGeometry.Ilmanen1995.StableUnitComponents
public import LeanGeometry.Ilmanen1995.SmallCurvatureScales
import Mathlib.Tactic.Choose

/-! # The whole graph estimate on sufficiently small scales

In Step 2 of Theorem 1, take the tangent graphs of a fixed family of
outer limits. The marked correspondence identifies the full inner supports
with these graphs. Thus the choice of a graph does not depend on either
the tolerance or the radius. The threshold on the radius may depend on
the point and tolerance in addition to the conditions in (22).
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold InnerProductSpace
open ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ ν : ℝ → Measure E} {σ : ℝ → Measure M} {y : E} {T : ℝ}
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular]
    {C : ℝ} {B : ℝ → ℝ}

section Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z U : Set E} {p : E} {L : Submodule ℝ E} {H : L → E}

/-- Both the printed squared slope term of (23) and the Hessian term
have the same combined budget, with independent points for the four norms.
The graph exhausts the whole support inside the indicated ball. -/
@[expose] public def HasGraphEstimateOnBall (Z : Set E) (p : E)
    (L : Submodule ℝ E) (H : L → E) (r s δ : ℝ) : Prop :=
  Module.finrank ℝ L = 2 ∧ H 0 = 0 ∧ fderiv ℝ H 0 = 0 ∧
    ∃ Ω : Set L, IsOpen Ω ∧ Metric.ball (0 : L) (s / 2) ⊆ Ω ∧ Ω ⊆ Metric.ball 0 s ∧
      (fun a : L ↦ p + (a : E) + H a) '' Ω = Z ∩ Metric.ball p s ∧
      ContDiffOn ℝ ∞ H Ω ∧ (∀ a ∈ Ω, H a ∈ Lᗮ) ∧
      ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ c ∈ Ω, ∀ d ∈ Ω,
        ‖H a‖ / r + ‖fderiv ℝ H b‖ + r * ‖fderiv ℝ H c‖ ^ 2 +
          r * ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) d) ≤ δ

/-- Actual suprema on the same open domain, with explicit bounded ranges.
No norm needs to attain its supremum there. -/
public theorem HasGraphEstimateOnBall.exists_suprema {r s δ : ℝ}
    (h : HasGraphEstimateOnBall Z p L H r s δ) (hr : 0 < r) (hs : 0 < s) :
    ∃ Ω : Set L, IsOpen Ω ∧ Metric.ball (0 : L) (s / 2) ⊆ Ω ∧ Ω ⊆ Metric.ball 0 s ∧
      (fun a : L ↦ p + (a : E) + H a) '' Ω = Z ∩ Metric.ball p s ∧
      ContDiffOn ℝ ∞ H Ω ∧ (∀ a ∈ Ω, H a ∈ Lᗮ) ∧
      BddAbove (range fun x : Ω ↦ ‖H x‖) ∧ BddAbove (range fun x : Ω ↦ ‖fderiv ℝ H x‖) ∧
      BddAbove (range fun x : Ω ↦ ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) x)) ∧
        (⨆ x : Ω, ‖H x‖) / r + (⨆ x : Ω, ‖fderiv ℝ H x‖) +
          r * (⨆ x : Ω, ‖fderiv ℝ H x‖) ^ 2 +
          r * (⨆ x : Ω, ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) x)) ≤ δ := by
  obtain ⟨_, _, _, Ω, ho, hi, hout, he, hc, hn, hsum⟩ := h
  exact ⟨Ω, ho, hi, hout, he, hc, hn, graph_bddAbove_and_ciSup_le_of_fourPoint_le
    ⟨0, hi (Metric.mem_ball_self (half_pos hs))⟩ hr hsum⟩

private theorem graph_estimate_of_eq
    (h : HasTangentGraphBounds Z U p L H) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ s ∈ Icc (r/4) (r/2), ∀ Y : Set E,
      Y ∩ Metric.ball p s = Z ∩ Metric.ball p s → HasGraphEstimateOnBall Y p L H r s δ := by
  filter_upwards [h.eventually_combined_opNorm hδ] with r hr
  intro s hs Y he
  obtain ⟨Ω, ho, hi, hout, hG, _, hc, hn, _, _, hsum⟩ := hr s hs
  exact ⟨h.1, h.2.1, h.2.2.1, Ω, ho, hi, hout, hG.trans he.symm, hc, hn, hsum⟩

end Graph

/-- At each center choose the planes and heights once. The same marked
components give the small area ratios, the exact graph sets and the count.
The two tolerances can be prescribed independently. -/
public theorem HasIntegralGaussianBlowup.unit_component_graph_estimates
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      ∀ p ∈ (ν (-1)).support \ Q, ∃ m : ℕ, 0 < m ∧ θ p = m ∧
        ∃ (L : Fin m → Submodule ℝ E) (H : ∀ j, L j → E),
          ∀ η > 0, ∀ δ > 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ s ∈ Icc (r/4) (r/2),
            ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
              HasEmbeddedComponentSequence S p (r/4) s η V ∧ HasLocalUnitComponents W θ p s V ∧
              (∀ z ∈ Metric.ball p s, θ z =
                (Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} : ℝ)) ∧
              ∃ e : Equiv.Perm (Fin m), ∀ j,
                HasGraphEstimateOnBall (surfaceVarifoldMass (V j)).support p
                  (L (e j)) (H (e j)) r s δ := by
  filter_upwards [h.stable_unit_components hsel] with ε hε
  obtain ⟨Q, hQ, hq⟩ := hε
  refine ⟨Q, hQ, ?_⟩
  intro p hp
  obtain ⟨m, hm, he, a, u, φ, V, _, _, hφ, _, hV, hsmall⟩ := hq p hp
  obtain ⟨_, _, _, _, hg, _⟩ := h
  have hf (j : Fin m) : ∃ (U : Set E) (L : Submodule ℝ E) (H : L → E),
      HasTangentGraphBounds (surfaceVarifoldMass (V j)).support U p L H := by
    obtain ⟨U, _, _, _, _, _, _, _, _, _, _, _, H, hH⟩ :=
      (hV.smooth_center_graph hg j).tangent_graph
    exact ⟨U, _, H, hH⟩
  choose U L H hH using hf
  refine ⟨m, hm, he, L, H, ?_⟩
  intro η hη δ hδ
  filter_upwards [hsmall η hη, eventually_all.mpr (fun j ↦ graph_estimate_of_eq (hH j) hδ)]
    with r hr hr'
  obtain ⟨s, hs, Y, hX, hY, e, heq⟩ := hr
  exact ⟨s, hs, Y, hX.of_comp hφ, hY, fun _ hz ↦ hY.count hg hz, e,
    fun j ↦ hr' (e j) s hs _ (heq j)⟩

/-- Step 2 on every sufficiently small scale. Any prescribed powers of
the concentration threshold are possible here because the required radius
may depend on both powers. This does not assert a power law for every
radius satisfying only (22). -/
public theorem HasIntegralGaussianBlowup.small_scale_component_graphs
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      ∀ R > 0, ∀ p ∈ ((ν (-1)).support ∩ Metric.ball 0 R) \ Q, ∃ m : ℕ, 0 < m ∧ θ p = m ∧
        ∃ i₀ : ℕ, ∀ γ α : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0,
          r ∈ Ioc 0 (ε/R) ∧ Metric.closedBall p r ⊆ Metric.ball 0 R \ Q ∧
          Λ (Metric.closedBall p r) < ENNReal.ofReal (ε^2) ∧
          (∀ i ≥ i₀, (S i).curvatureEnergyMeasure (Metric.closedBall p r) <
            ENNReal.ofReal (ε^2)) ∧
          ∃ s ∈ Icc (r/4) (r/2), ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
            HasEmbeddedComponentSequence S p (r/4) s (ε ^ γ) V ∧
            HasLocalUnitComponents W θ p s V ∧
            (∀ z ∈ Metric.ball p s, θ z =
              (Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} : ℝ)) ∧
            ∀ j, (surfaceVarifoldMass (V j)).restrict (Metric.ball p s) =
              (μHE[2] : Measure E).restrict ((surfaceVarifoldMass (V j)).support ∩
                Metric.ball p s) ∧
              (∀ z ∈ Metric.ball p s, ∀ ρ ∈ Ioc (0 : ℝ) s,
                (surfaceVarifoldMass (V j)).real (Metric.ball z ρ) ≤
                  Real.pi * (1 + ε ^ γ) * ρ ^ 2) ∧
              ∃ (L : Submodule ℝ E) (H : L → E),
                HasGraphEstimateOnBall (surfaceVarifoldMass (V j)).support p L H r s (ε ^ α) := by
  filter_upwards [h.unit_component_graph_estimates hsel, self_mem_nhdsWithin] with ε hε hpos
  obtain ⟨Q, hQ, hq⟩ := hε
  obtain ⟨_, _, _, _, hg, _⟩ := h
  refine ⟨Q, hQ, ?_⟩
  rintro R hR p ⟨⟨hp, hpR⟩, hpQ⟩
  obtain ⟨b, hb, i₀, hscale⟩ := hQ.small_scales hR isCompact_singleton
    (singleton_subset_iff.mpr (show p ∈ Metric.ball 0 R \ Q from ⟨hpR, hpQ⟩))
  obtain ⟨m, hm, he, L, H, hsmall⟩ := hq p ⟨hp, hpQ⟩
  refine ⟨m, hm, he, i₀, fun γ α ↦ ?_⟩
  have hγ := Real.rpow_pos_of_pos (show 0 < ε from hpos) γ
  filter_upwards [hscale, hsmall _ hγ _ (Real.rpow_pos_of_pos hpos α)] with r hscale' hr
  obtain ⟨hs, hl, hi⟩ := hscale'.2 p rfl
  obtain ⟨s, hsr, V, hX, hV, hcount, e, hgraph⟩ := hr
  exact ⟨hscale'.1, hs, hl.trans hb, fun i hle ↦ (hi i hle).trans hb, s, hsr, V, hX,
    hV, hcount, fun j ↦ ⟨hV.area hg j, fun _ hz _ hρ ↦ hX.mass_le hγ j hz hρ,
      L (e j), H (e j), hgraph j⟩⟩

end LeanGeometry.Ilmanen1995
