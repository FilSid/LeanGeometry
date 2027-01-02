module

import LeanGeometry.Ilmanen1995.AtlasMaterialImage
import LeanGeometry.Ilmanen1995.AtlasMaterialCuts
import Mathlib.Util.AssertNoSorry

/-! # Coverage after filling the omitted disks of the lift -/

namespace LeanGeometryTests.IlmanenAtlasMaterialImage

open Filter Function Set MeasureTheory Topology TopologicalSpace LeanGeometry.Ilmanen1995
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
    {K K' : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hK' : IsCompact K') (hK'Q : K' ⊆ Qᶜ) (hUK' : closure U ⊆ interior K')
    (O : J → Set D.atlas.manifold) (label : J → D.atlas.ι)
    (ho : ∀ j, IsOpen (O j)) (hcov : D.atlas.immersion ⁻¹' U ⊆ ⋃ j, O j)
    (hsub : ∀ j, O j ⊆ range (D.atlas.ιMap (label j))) :
    ∃ ζ > 0, ∃ η > 0, ∀ᶠ k in atTop, let X := S (D.diag k)
      ∀ (V : Opens D.atlas.manifold) (B : Opens M) (e : Diffeomorph IP IP V B ∞),
        D.atlas.immersion ⁻¹' K' ⊆ V →
        (∀ w : V, dist (X.position (e w).val) (D.atlas.immersion w.val) < ζ) →
      ∀ {ι : Type} (t : Finset ι) (z : ι → E) (s : ι → ℝ),
        (∀ j ∈ t, 0 ≤ s j) → (∑ j ∈ t, 2 * s j) < η →
        (∀ j, ∀ w : V, w.val ∈ O j → D.atlas.immersion w.val ∈ U →
          D.atlas.immersion w.val ∉ ⋃ v ∈ t, Metric.closedBall (z v) (s v) →
          (e w).val ∈ D.compSet (label j) k) →
        X.position ⁻¹' K ⊆ B :=
  D.exists_material_image_cover h hsel hnested hK hU hKU hK' hK'Q hUK' O label ho hcov hsub

-- The original lift on L supplies the labels. The extended diffeomorphism
-- on V only needs to agree with that lift on the common exterior.
example [Nonempty M] [Λ.Regular]
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C H)
    {d₀ : ℝ} (hd : d ≤ d₀) :
    ∃ Q, HasCurvatureConcentrationSet S Λ (ν (-1)).support Q (branchedConcentrationThreshold d₀) H ∧
      ∃ D : UnconditionalShrinkerAtlasData M E S W ν θ Q,
      ∀ K U K' : Set E, IsCompact K → IsOpen U → K ⊆ U → IsCompact K' → K' ⊆ Qᶜ →
        closure U ⊆ interior K' →
      ∀ (n : ℕ) (O : Fin n → Set D.atlas.manifold) (label : Fin n → D.atlas.ι),
        (∀ j, IsOpen (O j)) → D.atlas.immersion ⁻¹' U ⊆ ⋃ j, O j →
        (∀ j, O j ⊆ range (D.atlas.ιMap (label j))) →
      ∃ ζ > 0, ∃ η > 0, ∀ᶠ k in atTop, let X := S (D.diag k)
        ∀ (L : Opens D.atlas.manifold) (B₀ : Opens M) (Φ : Diffeomorph IP IP L B₀ ∞),
          (∀ j, ∀ w : L, w.val ∈ O j → (Φ w).val ∈ D.compSet (label j) k) →
        ∀ (t : Finset ℕ) (z : ℕ → E) (s : ℕ → ℝ),
          (∀ j ∈ t, 0 ≤ s j) → (∑ j ∈ t, 2 * s j) < η →
          D.atlas.immersion ⁻¹' (U \ ⋃ v ∈ t, Metric.closedBall (z v) (s v)) ⊆ L →
        ∀ (V : Opens D.atlas.manifold) (B : Opens M) (e : Diffeomorph IP IP V B ∞),
          D.atlas.immersion ⁻¹' K' ⊆ V →
          (∀ w : V, dist (X.position (e w).val) (D.atlas.immersion w.val) < ζ) →
          (∀ w : V, ∀ hw : w.val ∈ L, (e w).val = (Φ ⟨w.val, hw⟩).val) →
          ∀ x, X.position x ∈ K → ∃ w : V, (e w).val = x := by
  obtain ⟨Q, hQ, D, _, hnested⟩ := h.exists_atlas_with_nested_cuts hsel hd
  refine ⟨Q, hQ, D, ?_⟩
  intro K U K' hK hU hKU hK' hK'Q hUK' n O label ho hcov hsub
  obtain ⟨ζ, hζ, η, hη, hev⟩ :=
    D.exists_material_image_cover h hsel hnested hK hU hKU hK' hK'Q hUK' O label ho hcov hsub
  refine ⟨ζ, hζ, η, hη, ?_⟩
  filter_upwards [hev] with k hk
  intro X L B₀ Φ hlab t z s hs hsum hL V B e hV hdist he x hx
  have hxB : x ∈ B := by
    refine hk V B e hV hdist t z s hs hsum ?_ hx
    intro j w hw hwu hoff
    have hwL : w.val ∈ L := hL ⟨hwu, hoff⟩
    rw [he w hwL]
    exact hlab j ⟨w.val, hwL⟩ hw
  obtain ⟨w, hw⟩ := e.surjective ⟨x, hxB⟩
  exact ⟨w, congrArg Subtype.val hw⟩

assert_no_sorry UnconditionalShrinkerAtlasData.exists_material_image_cover

end LeanGeometryTests.IlmanenAtlasMaterialImage
