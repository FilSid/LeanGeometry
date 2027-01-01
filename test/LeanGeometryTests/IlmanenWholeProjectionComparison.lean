module

import LeanGeometry.Ilmanen1995.WholeProjectionComparison
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenWholeProjectionComparison

open LeanGeometry.Ilmanen1995 Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open ProperImmersedSurfaceSlice
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

assert_no_sorry HasWholeProjectionOn
assert_no_sorry HasWholeProjectionOn.mono
assert_no_sorry UnconditionalShrinkerAtlasData.eventually_exists_whole_projection_comparison

variable {M : Type} {E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {θ : E → ℝ} {C L : ℝ} {B : ℝ → ℝ} {Q : Set E} {ε : ℝ}
    {m : ℝ → Measure E} {A : Set E} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d : ℝ}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)


-- Choose the common cover before the error. The cut can depend on all
-- material obstacles. The raw image of its open part is the endpoint range.
example
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) :
    ∃ (K₃ : Set D.atlas.manifold) (S₀ : D.atlas.ProjectionStarCover K₃),
      ∀ η > 0, ∀ᶠ j in atTop,
        let X := (S (D.diag j)).position
        ∃ (V : Opens D.atlas.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞)
            (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ),
          (∑ i ∈ t, 2 * s i) < η ∧
          ∀ {C O : Set E}, IsClosed C → IsOpen O → O ⊆ C → C ⊆ K →
            (∀ z ∈ C \ O, ∀ i ∈ t, z ∉ closedBall (c i) (s i)) →
            ∃ H, HasMaterialProjectionStars S₀ X g H ∧
              ∃ hB : X ⁻¹' O ⊆ U, range (fun x : X ⁻¹' O ↦ H (0, g.symm ⟨x.val, hB x.property⟩)) =
                range (fun x : X ⁻¹' O ↦ (g.symm ⟨x.val, hB x.property⟩).val) := by
  obtain ⟨K₃, S₀, _, hc⟩ := D.eventually_exists_whole_projection_comparison (M' := M)
    h hsel hQ hd hε hnested hK hKQ
  refine ⟨K₃, S₀, fun η hη ↦ ?_⟩
  filter_upwards [hc ⟨half_pos zero_lt_one, le_rfl⟩ hη hη] with j hj
  obtain ⟨V, U, g, _, hU, F, he, _, _, ι, t, c, s, _, ht, _, hp⟩ := hj
  refine ⟨V, U, g, ι, t, c, s, ht, ?_⟩
  intro C O hC hO hOC hCK ha
  obtain ⟨π, hπ⟩ := hp g he hC hO hOC hCK ((preimage_mono hCK).trans hU) ha
  obtain ⟨H, hstar, hform⟩ := hπ.2.2
  have hraw := hπ.2.1.range_eq (Subset.refl _) (preimage_mono hOC) 0 1
  refine ⟨H, hstar, (preimage_mono (hOC.trans hCK)).trans hU, ?_⟩
  exact (congrArg range (funext fun x : (S (D.diag j)).position ⁻¹' O ↦ (hform 0 ⟨x.val, hOC x.property⟩).symm)).trans
    (hraw.trans (congrArg range (funext fun x ↦ hπ.2.1.1 ⟨x.val, hOC x.property⟩)))

end LeanGeometryTests.IlmanenWholeProjectionComparison
