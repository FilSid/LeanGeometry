module

import LeanGeometry.Ilmanen1995.AtlasSliceWinding
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith

namespace LeanGeometryTests.IlmanenAtlasSliceWinding

open LeanGeometry.Ilmanen1995

open MeasureTheory Set Metric
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "basis" => Module.Basis.finTwoProd ℝ

assert_no_sorry exists_smaller_radius_larger_normal_excess
assert_no_sorry EmbeddedShrinkerChartAtlas.annularNormalHeight
assert_no_sorry EmbeddedShrinkerChartAtlas.annularNormalHeight_le_of_radialSq_regular
assert_no_sorry projectedLevelDirection
assert_no_sorry projectedLevelDirection_speed_sq
assert_no_sorry UnconditionalShrinkerAtlasData.component_radiality_and_angular_speed
assert_no_sorry UnconditionalShrinkerAtlasData.exists_radius_projectedLevelDirection_deriv_ne_zero
assert_no_sorry sliceProjection
assert_no_sorry HasSliceWinding
assert_no_sorry levelComponent
assert_no_sorry EmbeddedShrinkerChartAtlas.HasLevelWindings
assert_no_sorry IsSliceArgument
assert_no_sorry exists_isSliceArgument
assert_no_sorry IsSliceArgument.turns
assert_no_sorry sphericalSlice_projection_bounds
assert_no_sorry exists_sphericalSlice_winding_length
assert_no_sorry IsSliceArgument.ncard_ray
assert_no_sorry exists_hasSliceWinding_of_normal_height
assert_no_sorry exists_regular_level_traversal
assert_no_sorry EmbeddedShrinkerChartAtlas.hasLevelWindings_of_normal_height
assert_no_sorry UnconditionalShrinkerAtlasData.hasLevelWindings_of_radialSq_regular

section

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ν : ℝ → Measure E} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} {θ : E → ℝ} {Q : Set E}
    {B : ℝ → ℝ} {ε₀ ε R η : ℝ} {q : E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
    [Λ.Regular] {F : ℝ × M → E} {μ : ℝ → Measure M} {y₀ : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {A : Set E} {τ : A → SurfacePlane E}
    {P₀ : ℝ → E → SurfacePlane E} {d C : ℝ}

example
    (h : HasIntegralGaussianBlowup m y₀ T ν W A θ τ P₀ d)
    (hsel : HasGaussianBlowupSelection F μ y₀ T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε₀ B)
    (hq : q ∈ Q) (hε : ε ∈ Ioc 0 ε₀) (hqR : ‖q‖ < R)
    (hη : 0 ≤ η)
    (hlocal : ∀ y : D.atlas.manifold, ∀ s > 0, s * R ≤ ε →
      closedBall (D.atlas.immersion y) s ⊆ ball 0 R \ Q →
      Λ (closedBall (D.atlas.immersion y) s) < ENNReal.ofReal (ε ^ 2) →
      let i := D.atlas.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis (D.atlas.sheetChart i y)) * s ≤ η) :
    ∃ s > 0, D.atlas.HasLevelWindings q s (16 * η) := by
  obtain ⟨δ, hδ, hw⟩ := D.exists_radius_hasLevelWindings h hsel hQ hq hε hqR hη hlocal
  exact ⟨δ / 2, half_pos hδ, hw _ ⟨half_pos hδ, half_lt_self hδ⟩⟩

end

assert_no_sorry UnconditionalShrinkerAtlasData.exists_radius_hasLevelWindings

end LeanGeometryTests.IlmanenAtlasSliceWinding
