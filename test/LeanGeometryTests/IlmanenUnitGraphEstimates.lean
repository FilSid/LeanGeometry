module

import LeanGeometry.Ilmanen1995.UnitGraphEstimates
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenUnitGraphEstimates

open LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold InnerProductSpace
open LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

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

-- Use the powers γ and γ/(4n) of Step 2. The graph and the cut have
-- the same radius s, including for the component with a given label.
example (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      ∀ R > 0, ∀ p ∈ ((ν (-1)).support ∩ Metric.ball 0 R) \ Q, ∃ m : ℕ, θ p = m ∧
        ∀ γ : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc 0 (ε/R) ∧
          Λ (Metric.ball p r) < ENNReal.ofReal (ε^2) ∧
          ∃ s ∈ Icc (r/4) (r/2), ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
            HasEmbeddedComponentSequence S p (r/4) s (ε ^ γ) V ∧
            ∀ j, ∃ (L : Submodule ℝ E) (H : L → E) (Ω : Set L),
              Module.finrank ℝ L = 2 ∧ IsOpen Ω ∧ ContDiffOn ℝ ∞ H Ω ∧
              (fun x : L ↦ p + (x : E) + H x) '' Ω =
                (surfaceVarifoldMass (V j)).support ∩ Metric.ball p s ∧
              (∀ x ∈ Ω, H x ∈ Lᗮ) ∧
              (⨆ x : Ω, ‖H x‖) / r + (⨆ x : Ω, ‖fderiv ℝ H x‖) +
                r * (⨆ x : Ω, ‖fderiv ℝ H x‖) ^ 2 +
                r * (⨆ x : Ω, ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) x)) ≤
                    ε ^ (γ / (4 * Module.finrank ℝ E : ℝ)) := by
  filter_upwards [h.small_scale_component_graphs hsel] with ε hε
  obtain ⟨Q, hQ, hq⟩ := hε
  refine ⟨Q, hQ, ?_⟩
  intro R hR p hp
  obtain ⟨m, _, he, _, hsmall⟩ := hq R hR p hp
  refine ⟨m, he, fun γ ↦ ?_⟩
  filter_upwards [hsmall γ (γ / (4 * Module.finrank ℝ E : ℝ))] with r hr
  obtain ⟨hR', _, hΛ, _, s, hs, V, hX, _, _, hV⟩ := hr
  refine ⟨hR', (measure_mono Metric.ball_subset_closedBall).trans_lt hΛ, s, hs, V, hX, ?_⟩
  intro j
  obtain ⟨_, _, L, H, hg⟩ := hV j
  have hs' : 0 < s := (div_pos hR'.1 (by norm_num : (0:ℝ) < 4)).trans_le hs.1
  obtain ⟨Ω, ho, _, _, heq, hc, hn, _, _, _, hsum⟩ := hg.exists_suprema hR'.1 hs'
  exact ⟨L, H, Ω, hg.1, ho, hc, heq, hn, hsum⟩

assert_no_sorry HasGraphEstimateOnBall
assert_no_sorry HasGraphEstimateOnBall.exists_suprema
assert_no_sorry HasIntegralGaussianBlowup.unit_component_graph_estimates
assert_no_sorry HasIntegralGaussianBlowup.small_scale_component_graphs

end LeanGeometryTests.IlmanenUnitGraphEstimates
