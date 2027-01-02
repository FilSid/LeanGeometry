module

import LeanGeometry.Ilmanen1995.UniformBranchDensity
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenUniformBranchDensity

open LeanGeometry.Ilmanen1995

open MeasureTheory Metric Set TopologicalSpace Filter Topology
open scoped ContDiff Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)

example (D : ℝ) :
    ∃ C₁ > (0 : ℝ), ∃ ε₄ > (0 : ℝ),
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
      [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
      [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
      {μ ν : ℝ → Measure E} {y : E} {T d : ℝ} {W : Measure (SurfaceVarifoldPoint E)}
      {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
      {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
      {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}
      {Q : Set E} {q : E} {ε₀ ε R r : ℝ} (H : UnconditionalShrinkerAtlasData M E S W ν θ Q),
      HasIntegralGaussianBlowup μ y T ν W A θ τ P d →
      HasGaussianBlowupSelection F ρ y T k t S W (ν (-1)) Λ C B → d ≤ D →
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε₀ B →
      ε ∈ Ioc 0 ε₀ → ε ≤ ε₄ → 0 < R → r ∈ Ioc 0 (ε / R) →
      ball q r ⊆ ball 0 R → Λ (ball q r \ {q}) < ENNReal.ofReal (ε ^ 2) →
      ∀ x ∈ H.atlas.immersion ⁻¹' (ball q (r / 2) \ {q}), ∀ U : Opens H.atlas.manifold,
        (U : Set H.atlas.manifold) =
          connectedComponentIn (H.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x →
        (∀ z ∈ U, letI : ChartedSpace ℂ H.atlas.manifold := atlasChartedSpaceComplex H.atlas
          mfderiv IC IR (atlasRadialSq H.atlas q) z ≠ 0) →
        H.atlas.HasAnnularIndexEstimate q r (sliceLengthFactor D) C₁ ε U ∧
          ∃ κ : ℕ, 0 < κ ∧ Tendsto (fun s : ℝ ↦
            (H.atlas.regionMass ((U : Set H.atlas.manifold) ∩ H.atlas.immersion ⁻¹' ball q s)).toReal /
              (Real.pi * s^2)) (𝓝[>] 0) (𝓝 (κ:ℝ)) := by
  obtain ⟨C₁,hC,e,he,hu⟩ := exists_uniform_annular_density_index D
  refine ⟨C₁,hC,e,he,?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ν y T d W A θ τ P F ρ k t S Λ hΛ C B Q q ε₀ ε R r H
    h hsel hd hQ hε hε₄ hR hr hb hm x hx U hU hreg
  have hindex := hu H h hsel hd hQ hε hε₄ hR hr hb hm x hx U hU hreg
  refine ⟨hindex.estimate,?_⟩
  obtain ⟨κ,hκ,_,_,_,hl,_⟩ := hindex
  refine ⟨κ,hκ,?_⟩
  apply hl.congr'
  exact Eventually.of_forall fun s ↦ by
    rw [EmbeddedShrinkerChartAtlas.regionDensityRatio,
      H.atlas.regionMeasure_apply U measurableSet_ball]

assert_no_sorry HasSliceWinding.hausdorff_image_zero
assert_no_sorry EmbeddedShrinkerChartAtlas.regionMeasure_apply
assert_no_sorry EmbeddedShrinkerChartAtlas.regionMeasure_sphere_zero
assert_no_sorry EmbeddedShrinkerChartAtlas.continuousAt_regionDensityRatio
assert_no_sorry EmbeddedShrinkerChartAtlas.HasAnnularDensityIndex.estimate
assert_no_sorry EmbeddedShrinkerChartAtlas.annular_density_of_nested
assert_no_sorry exists_uniform_annular_density_index

end LeanGeometryTests.IlmanenUniformBranchDensity
