module

import LeanGeometry.Ilmanen1995.Theorem1Parametrization
import Mathlib.Util.AssertNoSorry

/-! # Multiplicity, the branch equation and the atlas comparison on one surface -/

namespace LeanGeometryTests.IlmanenTheorem1Parametrization

open Filter Function MeasureTheory Metric Set Topology LeanGeometry.Ilmanen1995
open scoped ContDiff ENNReal InnerProductSpace Laplacian Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)

section Parametrization

variable {X E : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {ν : ℝ → Measure E} {Q : Set E} {f : X → E}
    (hf : IsBranchedShrinkerParametrization ν Q f)

include hf

-- The plane charts are determined by the given complex charts.
example :
    letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
    T2Space X ∧ SecondCountableTopology X ∧ IsManifold IC ∞ X ∧ IsManifold IP ∞ X ∧
    ContMDiff IC 𝓘(ℝ, E) ∞ f ∧ ContMDiff IP 𝓘(ℝ, E) ∞ f ∧
    IsProperMap f ∧ range f = (ν (-1)).support ∧
    (∀ s < 0, (ν s).support = range (fun x ↦ Real.sqrt (-s) • f x)) ∧
    (∀ x ∈ (univ : Set X) \ (f ⁻¹' Q),
      Injective (mfderiv IP 𝓘(ℝ, E) f x) ∧ Injective (mfderiv IC 𝓘(ℝ, E) f x)) ∧
    IsClosed (f ⁻¹' Q) ∧ IsDiscrete (f ⁻¹' Q) ∧ branchLocus f ⊆ f ⁻¹' Q ∧
    IsClosed (branchLocus f) ∧ IsDiscrete (branchLocus f) ∧ f '' branchLocus f ⊆ Q :=
  ⟨hf.t2, hf.secondCountable, hf.isManifold_complex, hf.isManifold_plane,
    hf.smooth_complex, hf.smooth_plane, hf.proper, hf.range_eq, hf.support_eq, hf.immersion,
    hf.isClosed_preimage, hf.isDiscrete_preimage, hf.branch_subset, hf.isClosed_branchLocus,
    hf.isDiscrete_branchLocus, hf.branch_image_subset⟩

-- The equation is available even at a branch point.
example (x : X) :
    ∃ e ∈ IsManifold.maximalAtlas IC ∞ X, x ∈ e.source ∧
      ContDiffOn ℝ ∞ (f ∘ e.symm) e.target ∧
      ∀ w ∈ e.target,
        let g := f ∘ e.symm
        ‖fderiv ℝ g w 1‖ = ‖fderiv ℝ g w Complex.I‖ ∧
        ⟪fderiv ℝ g w 1, fderiv ℝ g w Complex.I⟫_ℝ = 0 ∧
        Δ g w + (1 / 2 : ℝ) • (‖fderiv ℝ g w 1‖ ^ 2 • g w -
          ⟪g w, fderiv ℝ g w 1⟫_ℝ • fderiv ℝ g w 1 -
          ⟪g w, fderiv ℝ g w Complex.I⟫_ℝ • fderiv ℝ g w Complex.I) = 0 :=
  hf.conformal x

example {z : E} (hz : z ∈ (ν (-1)).support \ Q) :
    (f ⁻¹' {z}).Finite ∧
    Tendsto (fun r ↦ (ν (-1)).real (Metric.ball z r) / (Real.pi * r ^ 2))
      (𝓝[>] 0) (𝓝 (Nat.card (f ⁻¹' {z}) : ℝ)) :=
  hf.regular_fiber z hz

end Parametrization

-- The supplied atlas and density function persist through the genus bound.
universe uE in
example
    {M : Type} {E : Type uE}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {B : ℝ → ℝ}
    {ε : ℝ} {Q : Set E} {G : ℕ}
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hε : 0 < ε) (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞)) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    letI : ChartedSpace Plane D.atlas.manifold := chartedSpacePlaneOfComplex D.atlas.manifold
    ∃ (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      IsBranchedShrinkerParametrization ν Q f ∧
      materialTwiceCappedGenus ∞ (univ : Set X) ≤ (G : ℕ∞) ∧
      (∀ z ∈ (ν (-1)).support \ Q, (Nat.card (f ⁻¹' {z}) : ℝ) = θ z) ∧
      ∀ (U : Set E) (_ : IsOpen U), U ⊆ Qᶜ →
        ∃ (hV₁ : IsOpen (D.atlas.immersion ⁻¹' U)) (hV₂ : IsOpen (f ⁻¹' U)),
          letI : ChartedSpace Plane ↥(D.atlas.immersion ⁻¹' U) :=
            TopologicalSpace.Opens.instChartedSpace (s := ⟨D.atlas.immersion ⁻¹' U, hV₁⟩)
          letI : ChartedSpace Plane ↥(f ⁻¹' U) :=
            TopologicalSpace.Opens.instChartedSpace (s := ⟨f ⁻¹' U, hV₂⟩)
          Nonempty (Diffeomorph IP IP ↥(D.atlas.immersion ⁻¹' U) ↥(f ⁻¹' U) ∞) :=
  exists_branchedShrinkerParametrization_of_atlas h hsel hQ hε D hG

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

universe uE in
example
    {M : Type} {E : Type uE}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {B : ℝ → ℝ}
    {ε : ℝ} {Q : Set E} {G : ℕ}
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hε : 0 < ε) (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞)) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    letI : ChartedSpace Plane D.atlas.manifold := chartedSpacePlaneOfComplex D.atlas.manifold
    ∃ (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      (∃ (V : TopologicalSpace.Opens X) (i : Diffeomorph IP IP D.atlas.manifold V ∞),
        (V : Set X) = f ⁻¹' Qᶜ ∧ ∀ y, f (i y).val = D.atlas.immersion y) ∧
      IsBranchedShrinkerParametrization ν Q f ∧ ∀ q ∈ Q, ∃ δ > 0, ∀ r ∈ Ioc 0 δ,
        ∃ (n : ℕ) (ψ : Fin n → 𝔻* → X), 0 < n ∧
          (∀ i, IsOpenEmbedding (ψ i)) ∧
          (∀ i z, ‖f (ψ i z) - q‖ = r * ‖(z : ℂ)‖) ∧
          Pairwise (fun i j ↦ Disjoint (range (ψ i)) (range (ψ j))) ∧
          f ⁻¹' (ball q r \ {q}) = ⋃ i, range (ψ i) ∧
          (∀ i, ∀ K : Set E, IsCompact K → K ⊆ ball q r \ {q} →
            IsCompact ((f ∘ ψ i) ⁻¹' K)) ∧
          (∀ i, Measurable (fun z ↦
            (Nat.card ↥((f ∘ ψ i) ⁻¹' {z}) : ℝ≥0∞))) ∧
          (ν (-1)).restrict (ball q r \ {q}) =
            ∑ i, (μHE[2] : Measure E).withDensity
              (fun z ↦ (Nat.card ↥((f ∘ ψ i) ⁻¹' {z}) : ℝ≥0∞)) := by
  obtain ⟨X, tX, cX, f, hf, _, _, hends, hi, _⟩ :=
    exists_branchedShrinkerParametrization_with_inclusion h hsel hQ hε D hG
  exact ⟨X, tX, cX, f, hi, hf, hends⟩

assert_no_sorry HasAnnularMassAt
assert_no_sorry exists_branchedShrinkerParametrization_with_inclusion
assert_no_sorry exists_branchedShrinkerParametrization_with_ends
assert_no_sorry IsBranchedShrinkerParametrization
assert_no_sorry exists_branchedShrinkerParametrization_of_atlas

end LeanGeometryTests.IlmanenTheorem1Parametrization
