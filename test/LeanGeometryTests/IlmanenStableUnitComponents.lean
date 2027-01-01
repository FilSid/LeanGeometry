module

import LeanGeometry.Ilmanen1995.StableUnitComponents
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenStableUnitComponents

open LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold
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

-- Choose the outer labels once. Every inner extraction, even after
-- forgetting the outer subsequence, realizes each label on its full ball.
example
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      ∀ p ∈ (ν (-1)).support \ Q, ∃ m : ℕ, θ p = m ∧
        ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
          ∀ η > 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ s ∈ Icc (r/4) (r/2),
            ∃ L : Fin m → Measure (SurfaceVarifoldPoint E),
              HasEmbeddedComponentSequence S p (r/4) s η L ∧
              ∀ i, ∃ j, (surfaceVarifoldMass (L j)).support ∩ Metric.ball p s =
                (surfaceVarifoldMass (V i)).support ∩ Metric.ball p s := by
  filter_upwards [h.stable_unit_components hsel] with ε hε
  obtain ⟨Q, hQ, hq⟩ := hε
  refine ⟨Q, hQ, ?_⟩
  intro p hp
  obtain ⟨m, _, he, _, _, _, V, _, _, hφ, _, _, hsmall⟩ := hq p hp
  refine ⟨m, he, V, fun η hη ↦ ?_⟩
  filter_upwards [hsmall η hη] with r hr
  obtain ⟨s, hs, L, hL, _, e, hperm⟩ := hr
  refine ⟨s, hs, L, hL.of_comp hφ, fun i ↦ ⟨e.symm i, ?_⟩⟩
  rw [hperm, e.apply_symm_apply]

assert_no_sorry HasEmbeddedComponentSequence.of_comp
assert_no_sorry HasIntegralGaussianBlowup.stable_unit_components

end LeanGeometryTests.IlmanenStableUnitComponents
