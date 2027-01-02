module

import LeanGeometry.MeanCurvatureFlow.TangentFlow.BranchedShrinker
import Mathlib.Util.AssertNoSorry

/-! # Mass from the actual annuli in the regular atlas -/

namespace LeanGeometryTests.IlmanenAtlasAnnularMass

open LeanGeometry.Ilmanen1995
open Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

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
    ∃ δ > 0, ball q δ ∩ Q ⊆ {q} ∧ ∀ r ∈ Ioc 0 δ,
      ∃ (n : ℕ) (ψ : Fin n → 𝔻* → D.atlas.manifold), 0 < n ∧
        (∀ i, IsOpenEmbedding (ψ i)) ∧
        (∀ i z, ‖D.atlas.immersion (ψ i z) - q‖ = r * ‖(z : ℂ)‖) ∧
        Pairwise (fun i j ↦ Disjoint (range (ψ i)) (range (ψ j))) ∧
        D.atlas.immersion ⁻¹' (ball q r \ {q}) = ⋃ i, range (ψ i) ∧
        (∀ i, ∀ K : Set E, IsCompact K → K ⊆ ball q r \ {q} →
          IsCompact ((D.atlas.immersion ∘ ψ i) ⁻¹' K)) ∧
        (∀ i, Measurable (fun z ↦
          (Nat.card ↥((D.atlas.immersion ∘ ψ i) ⁻¹' {z}) : ℝ≥0∞))) ∧
        (ν (-1)).restrict (ball q r \ {q}) =
          ∑ i, (μHE[2] : Measure E).withDensity
            (fun z ↦ (Nat.card ↥((D.atlas.immersion ∘ ψ i) ⁻¹' {z}) : ℝ≥0∞)) :=
  D.exists_annular_ends_with_mass h hsel hQ q hq

assert_no_sorry UnconditionalShrinkerAtlasData.exists_annular_ends_with_mass

end LeanGeometryTests.IlmanenAtlasAnnularMass
