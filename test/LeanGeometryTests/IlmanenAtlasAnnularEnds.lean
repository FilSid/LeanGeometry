module

import LeanGeometry.Ilmanen1995.AtlasAnnularEnds
import LeanGeometry.Ilmanen1995.AnnularEndDecomposition
import Mathlib.Tactic.NormNum
import Mathlib.Util.AssertNoSorry

/-! # Annuli of the selected regular atlas at a concentration point -/

namespace LeanGeometryTests.IlmanenAtlasAnnularEnds

open LeanGeometry.Ilmanen1995 Function MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff Manifold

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
        D.atlas.immersion ⁻¹' (ball q r \ {q}) = ⋃ i, range (ψ i) :=
  D.exists_annular_ends h hsel hQ q hq

-- Each sheet is connected even when its ambient image meets another sheet.
example
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B) (q : E) (hq : q ∈ Q) :
    ∃ δ > 0, ∀ r ∈ Ioc 0 δ, ∃ (n : ℕ) (U : Fin n → Set D.atlas.manifold),
      0 < n ∧ (∀ i, IsOpen (U i) ∧ IsConnected (U i)) ∧
      Pairwise (fun i j ↦ Disjoint (U i) (U j)) ∧
      D.atlas.immersion ⁻¹' (ball q r \ {q}) = ⋃ i, U i := by
  obtain ⟨δ, hδ, _, h⟩ := D.exists_annular_ends h hsel hQ q hq
  refine ⟨δ, hδ, fun r hr ↦ ?_⟩
  obtain ⟨n, ψ, hn, he, _, hd, hcov⟩ := h r hr
  let _ : PreconnectedSpace 𝔻* :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_puncturedBall_complex zero_lt_one)
  let _ : Nonempty 𝔻* := ⟨⟨1 / 2, by norm_num [mem_ball, dist_zero_right]⟩⟩
  exact ⟨n, fun i ↦ range (ψ i), hn, fun i ↦ ⟨(he i).isOpen_range,
    range_nonempty _, isPreconnected_range (he i).continuous⟩, hd, hcov⟩

assert_no_sorry UnconditionalShrinkerAtlasData.exists_annular_ends

end LeanGeometryTests.IlmanenAtlasAnnularEnds
