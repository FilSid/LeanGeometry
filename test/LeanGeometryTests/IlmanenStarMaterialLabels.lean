module

import LeanGeometry.Ilmanen1995.StarMaterialLabels
import LeanGeometry.Ilmanen1995.MaterialSheetDisks
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenStarMaterialLabels

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
open Filter Function Metric Set TopologicalSpace MeasureTheory Topology
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

assert_no_sorry UnconditionalShrinkerAtlasData.exists_star_material_labels

/-- The same chart label describes the entire disk core, the region where
the material immersion is embedded and the star providing the projection. -/
theorem material_star_disk
    {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ} {m : ℝ → Measure E}
    {k t : ℕ → ℝ} {Λ : Measure E} {A : Set E} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d L : ℝ} {B : ℝ → ℝ}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ L B)
    {p : E} (hp : p ∈ (ν (-1)).support \ Q) {n : ℕ}
    (hθ : θ p = n) (hcuts : HasNestedMaterialCuts (S ∘ D.diag) p n)
    {K : Set D.atlas.manifold} (hK : IsCompact K)
    (hL : D.atlas.immersion ⁻¹' {p} ⊆ K) (C : D.atlas.ProjectionStarCover K)
    {ρ : ℝ} (hρ : 0 < ρ) {J : Type} (O : J → Set D.atlas.manifold) (lab : J → D.atlas.ι)
    (ho : ∀ u, IsOpen (O u)) (hO : D.atlas.immersion ⁻¹' {p} ⊆ ⋃ u, O u)
    (hl : ∀ u, O u ⊆ range (D.atlas.ιMap (lab u))) :
    let Y := ↥(D.atlas.immersion ⁻¹' {p})
    ∃ (i : Y → D.atlas.ι) (c : Y → K), (∀ q, q.val ∈ range (D.atlas.ιMap (i q)) ∧
      c q ∈ C.centers ∧ q.val ∈ C.patch (c q) ∧ C.formula (c q) p = q.val) ∧
    ∃ ε > 0, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop,
      let X := (S (D.diag j)).position
      (∃ r, (S (D.diag j)).IsCoveringMaterialCut p a r n) ∧
      ∀ r, (S (D.diag j)).IsCoveringMaterialCut p a r n →
        ∀ (V : Opens D.atlas.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞),
        D.atlas.immersion ⁻¹' ball p ρ ⊆ V → X ⁻¹' closedBall p r ⊆ U →
        (∀ z : V, dist (X (g z).val) (D.atlas.immersion z.val) < a) →
        ∀ {ι : Type} (R : ι → Opens D.atlas.manifold),
          Pairwise (Disjoint on fun t ↦ (R t : Set D.atlas.manifold)) →
          (∀ t, ∀ x ∈ R t, ∀ y ∈ R t, dist (D.atlas.immersion x) (D.atlas.immersion y) < ε) →
          (∀ u, ∀ z : V, z.val ∈ O u → (∀ t, z.val ∉ R t) → (g z).val ∈ D.compSet (lab u) j) →
          ∀ q, ∃ B : CollaredRegion M,
            B.SigmaBar = D.compSet (i q) j ∩ X ⁻¹' closedBall p r ∧
            B.SigmaBar = C.materialPatch g (c q) ∩ X ⁻¹' closedBall p r ∧
            IsEmbedding (fun x : B.SigmaBar ↦ X x.val) ∧
            Nonempty (Diffeomorph IP IP B.uOpen CollaredRegion.modelDisk ∞) := by
  intro Y
  obtain ⟨i, c, hi, ε, hε, htail⟩ :=
    D.exists_star_material_labels h hsel hp hθ hcuts hK hL C hρ O lab ho hO hl
  obtain ⟨hf, _⟩ :=
    D.atlas.fiber_multiplicity_eq_density (D.fiber_finite p hp) (D.fiber_mult p hp)
  let : Finite Y := hf.to_subtype
  have hemb (q : Y) : ∀ᶠ j in atTop, IsClosedEmbedding
      ((D.compSet (i q) j).domRestrict (S (D.diag j)).position) := by
    obtain ⟨_, _, hj⟩ := D.eventually_embedded_compSet (i q)
    exact hj.mono fun _ hj ↦ hj.2.2.1
  refine ⟨i, c, hi, ε, hε, ?_⟩
  filter_upwards [htail] with a ha
  filter_upwards [ha, eventually_all.mpr hemb] with j hj he
  intro X
  refine ⟨hj.1, ?_⟩
  intro r hr V U g hV hU hd ι R hpair hdiam hext q
  obtain ⟨e, heq⟩ := hj.2 r hr V U g hV hU hd R hpair hdiam hext
  obtain ⟨B, hB, d, _⟩ := hr.exists_material_disk (hsel.1.2.2.2.1 (D.diag j)).2.2.2.2.1 (e q)
  have hb := hB.trans (heq q).1
  have hsub : B.SigmaBar ⊆ D.compSet (i q) j := hb.le.trans inter_subset_left
  exact ⟨B, hb, hB.trans (heq q).2, (he q).isEmbedding.comp (IsEmbedding.inclusion hsub), ⟨d⟩⟩

assert_no_sorry material_star_disk

end LeanGeometryTests.IlmanenStarMaterialLabels
