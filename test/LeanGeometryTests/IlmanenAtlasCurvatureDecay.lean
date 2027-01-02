module

import LeanGeometry.Ilmanen1995.AtlasCurvatureDecay
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenAtlasCurvatureDecay

open LeanGeometry.Ilmanen1995 Filter MeasureTheory Metric Set Topology
open scoped ContDiff Manifold ENNReal
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "basis" => Module.Basis.finTwoProd ℝ

assert_no_sorry HasLocalUnitSheets.improved_plane_graph_estimate
assert_no_sorry HasUniformSheetEstimates
assert_no_sorry HasUniformSheetEstimates.active_graph
assert_no_sorry HasUniformSheetEstimates.chosen_curvature
assert_no_sorry exists_uniform_sheet_estimates
assert_no_sorry exists_prescribed_atlas_curvature_threshold
assert_no_sorry UnconditionalShrinkerAtlasData.tendsto_scaled_chosen_curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
    {μ ν : ℝ → Measure E} {x : E} {T d : ℝ} {W : Measure (SurfaceVarifoldPoint E)}
    {A Q : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup μ x T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F ρ x T k t S W (ν (-1)) Λ C B)

include h hsel

/-- Uniformity in the ambient ball allows the same tolerance at arbitrarily
distant centers and simultaneously on all preimages of each center. -/
theorem every_chart_lift :
    ∃ K > (0 : ℝ), ∃ e > (0 : ℝ), ∀ ε ∈ Ioc 0 e, ∀ R : ℝ, ∀ p : E, ∀ s > 0,
      s * R ≤ ε → closedBall p s ⊆ ball 0 R \ Q →
      Λ (closedBall p s) < ENNReal.ofReal (ε ^ 2) →
      ∀ y : D.atlas.manifold, D.atlas.immersion y = p →
        let i := D.atlas.chosenIdx y
        Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis (D.atlas.sheetChart i y)) * s ≤
          K * ε := by
  obtain ⟨K, hK, e, he, hu⟩ := exists_prescribed_atlas_curvature_threshold d
  refine ⟨K, hK, e, he, ?_⟩
  rintro ε hε R p s hs hsize hb hΛ y rfl
  exact hu h hsel le_rfl D hε y s hs hsize hb hΛ

/-- No sheet selection or choice of a punctured disk is needed for a path
whose image approaches the puncture. -/
theorem along_path {q : E} (γ : ℝ → D.atlas.manifold)
    (hγ : Tendsto (D.atlas.immersion ∘ γ) (𝓝[>] 0) (𝓝[≠] q)) :
    Tendsto (fun t ↦ let i := D.atlas.chosenIdx (γ t)
      Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis (D.atlas.sheetChart i (γ t))) *
        ‖D.atlas.immersion (γ t) - q‖) (𝓝[>] 0) (𝓝 0) :=
  (D.tendsto_scaled_chosen_curvature h hsel q).comp
    (tendsto_comap_iff.mpr hγ : Tendsto γ (𝓝[>] 0) (comap D.atlas.immersion (𝓝[≠] q)))

assert_no_sorry every_chart_lift
assert_no_sorry along_path

end LeanGeometryTests.IlmanenAtlasCurvatureDecay
