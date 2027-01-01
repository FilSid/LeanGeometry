module

import LeanGeometry.Ilmanen1995.AtlasMaterialSurjectivity
import LeanGeometry.Ilmanen1995.AtlasMaterialCuts
import Mathlib.Util.AssertNoSorry

/-! # Coverage by lifted regions on the selected atlas diagonal -/

namespace LeanGeometryTests.IlmanenAtlasMaterialSurjectivity

open Filter Function Set MeasureTheory Topology LeanGeometry.Ilmanen1995
open LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {Λ : Measure E} {A : Set E} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {H : ℝ → ℝ}

example {J : Type*} {U : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C H)
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    {K : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hUQ : U ⊆ Qᶜ)
    (O : J → Set D.atlas.manifold) (label : J → D.atlas.ι)
    (ho : ∀ j, IsOpen (O j)) (hcov : D.atlas.immersion ⁻¹' U ⊆ ⋃ j, O j)
    (hsub : ∀ j, O j ⊆ range (D.atlas.ιMap (label j))) :
    ∃ ζ > 0, ∃ η > 0, ∀ᶠ k in atTop, let X := S (D.diag k)
      ∀ B : Set M, IsOpen B → IsOpen (X.position ⁻¹' U \ B) →
      ∀ (V : Set D.atlas.manifold) (Φ : D.atlas.manifold → M), Φ '' V ⊆ B →
        (∀ j, ∀ w ∈ V ∩ O j, Φ w ∈ D.compSet (label j) k) →
        (∀ w ∈ V, dist (X.position (Φ w)) (D.atlas.immersion w) < ζ) →
      ∀ {ι : Type} (t : Finset ι) (z : ι → E) (s : ι → ℝ),
        (∀ j ∈ t, 0 ≤ s j) → (∑ j ∈ t, 2 * s j) < η →
        (∀ w, D.atlas.immersion w ∈ U →
          D.atlas.immersion w ∉ ⋃ v ∈ t, Metric.closedBall (z v) (s v) → w ∈ V) →
        X.position ⁻¹' K ⊆ B :=
  D.exists_material_surjectivity h hsel hnested hK hU hKU hUQ O label ho hcov hsub

-- Choose the actual atlas and apply coverage to the image of a lift.
-- The slice, labels and cuts refer to a single diagonal throughout.
example [Nonempty M] [Λ.Regular]
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C H)
    {d₀ : ℝ} (hd : d ≤ d₀) :
    ∃ Q, HasCurvatureConcentrationSet S Λ (ν (-1)).support Q (branchedConcentrationThreshold d₀) H ∧
      ∃ D : UnconditionalShrinkerAtlasData M E S W ν θ Q,
      ∀ K U : Set E, IsCompact K → IsOpen U → K ⊆ U → U ⊆ Qᶜ →
      ∀ (n : ℕ) (O : Fin n → Set D.atlas.manifold) (label : Fin n → D.atlas.ι),
        (∀ j, IsOpen (O j)) → D.atlas.immersion ⁻¹' U ⊆ ⋃ j, O j →
        (∀ j, O j ⊆ range (D.atlas.ιMap (label j))) →
      ∃ ζ > 0, ∃ η > 0, ∀ᶠ k in atTop, let X := S (D.diag k)
        ∀ (V : Set D.atlas.manifold) (Φ : D.atlas.manifold → M),
          IsOpen (Φ '' V) → IsOpen (X.position ⁻¹' U \ Φ '' V) →
          (∀ j, ∀ w ∈ V ∩ O j, Φ w ∈ D.compSet (label j) k) →
          (∀ w ∈ V, dist (X.position (Φ w)) (D.atlas.immersion w) < ζ) →
        ∀ (t : Finset ℕ) (z : ℕ → E) (s : ℕ → ℝ),
          (∀ j ∈ t, 0 ≤ s j) → (∑ j ∈ t, 2 * s j) < η →
          (∀ w, D.atlas.immersion w ∈ U →
            D.atlas.immersion w ∉ ⋃ v ∈ t, Metric.closedBall (z v) (s v) → w ∈ V) →
          ∀ x, X.position x ∈ K → ∃ w ∈ V, Φ w = x := by
  obtain ⟨Q, hQ, D, _, hnested⟩ := h.exists_atlas_with_nested_cuts hsel hd
  refine ⟨Q, hQ, D, ?_⟩
  intro K U hK hU hKU hUQ n O label ho hcov hsub
  obtain ⟨ζ, hζ, η, hη, hev⟩ :=
    D.exists_material_surjectivity h hsel hnested hK hU hKU hUQ O label ho hcov hsub
  refine ⟨ζ, hζ, η, hη, ?_⟩
  filter_upwards [hev] with k hk
  intro X V Φ hi hrel hlabel hdist t z s hs hsum hV x hx
  exact hk (Φ '' V) hi hrel V Φ Subset.rfl hlabel hdist t z s hs hsum hV hx

assert_no_sorry UnconditionalShrinkerAtlasData.exists_material_surjectivity

end LeanGeometryTests.IlmanenAtlasMaterialSurjectivity
