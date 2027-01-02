module

import LeanGeometry.Ilmanen1995.UniformLevelWindings
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenUniformLevelWindings

open LeanGeometry.Ilmanen1995 MeasureTheory Metric Set
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

assert_no_sorry exists_uniform_traversal_windings
assert_no_sorry exists_small_radius_windings

-- A caller need only choose the actual concentration point.
example (D : ℝ) :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
      [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
      [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
      {μ ν : ℝ → Measure E} {y : E} {T d : ℝ} {W : Measure (SurfaceVarifoldPoint E)}
      {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
      {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
      {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}
      {Q : Set E} {q : E} {ε₀ : ℝ} (H : UnconditionalShrinkerAtlasData M E S W ν θ Q),
      HasIntegralGaussianBlowup μ y T ν W A θ τ P d →
      HasGaussianBlowupSelection F ρ y T k t S W (ν (-1)) Λ C B → d ≤ D →
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε₀ B →
      q ∈ Q → 0 < ε₀ →
      ∃ α > (0 : ℝ), ∃ r > 0, ∀ s ∈ Ioo 0 r, H.atlas.HasBoundedLevelWindings q s (sliceLengthFactor D) α := by
  obtain ⟨K, hK, w, hw, h⟩ := exists_small_radius_windings D
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ν y T d W A θ τ P F ρ k t S Λ hΛ C B Q q ε₀ H
    hg hs hd hQ hq hε
  have hpos := lt_min hε hw
  exact ⟨K * min ε₀ w, mul_pos hK hpos, h H hg hs hd hQ hq
    (lt_add_one ‖q‖) ⟨hpos, min_le_left _ _⟩ (min_le_right _ _)⟩

end LeanGeometryTests.IlmanenUniformLevelWindings
