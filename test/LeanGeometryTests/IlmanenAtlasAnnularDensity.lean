module

import LeanGeometry.Ilmanen1995.AnnularDensityForget
import LeanGeometry.Ilmanen1995.AtlasAnnularDensity
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenAtlasAnnularDensity

open LeanGeometry.Ilmanen1995

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {B : ℝ → ℝ} {Q : Set E} {ε : ℝ}

example
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B) (q : E) (hq : q ∈ Q) :
    (∃ k : ℕ, 0 < k ∧ Tendsto (fun s ↦ (ν (-1)).real (ball q s) / (Real.pi * s^2))
      (𝓝[>] 0) (𝓝 (k : ℝ))) ∧
    ∃ δ > 0, ∀ r ∈ Ioc 0 δ, HasAnnularMassAt (ν (-1)) D.atlas.immersion q r := by
  obtain ⟨δ,hδ,_,hm⟩ := D.exists_annular_ends_with_density h hsel hQ q hq
  exact ⟨(hm δ ⟨hδ,le_rfl⟩).integral_density,δ,hδ,fun r hr ↦ (hm r hr).mass⟩

assert_no_sorry HasAnnularDensityAt.punctureFilling
assert_no_sorry EmbeddedShrinkerChartAtlas.regionMeasure_range
assert_no_sorry EmbeddedShrinkerChartAtlas.tendsto_sum_region_density
assert_no_sorry radial_annulus_component
assert_no_sorry UnconditionalShrinkerAtlasData.exists_annular_ends_with_density
assert_no_sorry HasAnnularDensityAt.mass
assert_no_sorry HasAnnularDensityAt.integral_density

end LeanGeometryTests.IlmanenAtlasAnnularDensity
