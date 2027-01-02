module

import LeanGeometry.Ilmanen1995.SheetAtlasCurvature
import LeanGeometry.Ilmanen1995.AtlasSliceWinding
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenSheetAtlasCurvature

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData
open MeasureTheory Set Metric
open scoped ContDiff Manifold

local notation "P" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, P)

assert_no_sorry norm_chartNormalHessian_le_chartMaxNormalCurvature
assert_no_sorry sqrt_chartSecondFundamentalSq_le_two_mul_chartMaxNormalCurvature
assert_no_sorry exists_chartMaxNormalCurvature_eq_of_finite_cover
assert_no_sorry UnconditionalShrinkerAtlasData.chosen_curvature_le_of_cover
assert_no_sorry chosen_curvature_le_of_sheets
assert_no_sorry chosen_curvature_le_of_comparable_sheets

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace P M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ν : ℝ → Measure E} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} {θ : E → ℝ} {Q : Set E}
    {B : ℝ → ℝ} {ε₀ ε R η δ σ : ℝ} {q : E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
    [Λ.Regular] {F : ℝ × M → E} {μ : ℝ → Measure M} {y₀ : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {A : Set E} {τ : A → SurfacePlane E}
    {P₀ : ℝ → E → SurfacePlane E} {d C : ℝ}

/-- For all sufficiently small regular levels, supply the local curvature
input using sheets whose windows have a fixed lower radius ratio. -/
private theorem windingsClient
    (h : HasIntegralGaussianBlowup m y₀ T ν W A θ τ P₀ d)
    (hsel : HasGaussianBlowupSelection F μ y₀ T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε₀ B)
    (hq : q ∈ Q) (he : ε ∈ Ioc 0 ε₀) (hqR : ‖q‖ < R)
    (hη : 0 < η) (hdim : Module.finrank ℝ E = 3) (hσ : 0 < σ)
    (hε : ε ≤ 1/1024) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/512)
    (herr : ε ^ 2 + 2048 * (324 * (η + ε / 128)) ≤ δ ^ 2)
    (hsheets : ∀ y : D.atlas.manifold, ∀ s > 0, s * R ≤ ε →
      closedBall (D.atlas.immersion y) s ⊆ ball 0 R \ Q →
      Λ (closedBall (D.atlas.immersion y) s) < ENNReal.ofReal (ε ^ 2) →
      ∃ (r : ℝ) (n : ℕ) (V : Fin n → Measure (SurfaceVarifoldPoint E)),
        σ * s ≤ r ∧ r ≤ s ∧ HasLocalUnitSheets W θ (D.atlas.immersion y) r η V) :
    ∃ a > 0, ∀ t ∈ Ioo 0 a, D.atlas.HasLevelWindings q t (16 * (4096 * δ / σ)) := by
  refine D.exists_radius_hasLevelWindings h hsel hQ hq he hqR (by positivity) ?_
  intro y s hs hsmall hb hm
  obtain ⟨r, n, V, hlo, hhi, hc⟩ := hsheets y s hs hsmall hb hm
  exact D.chosen_curvature_le_of_comparable_sheets y h hc hη hdim hs hsmall hb
    hσ hlo hhi hε hδ hδ' herr

assert_no_sorry windingsClient
end LeanGeometryTests.IlmanenSheetAtlasCurvature
