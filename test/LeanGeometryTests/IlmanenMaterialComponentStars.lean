module

import LeanGeometry.Ilmanen1995.MaterialComponentStars
import LeanGeometry.Ilmanen1995.AtlasMaterialLabels
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenMaterialComponentStars

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
open LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
open Filter Function Metric Set TopologicalSpace MeasureTheory Topology
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

assert_no_sorry ProjectionStarCover.ComponentStars
assert_no_sorry ProjectionStarCover.nonempty_componentStars
assert_no_sorry ProjectionStarCover.ComponentStars.center
assert_no_sorry ProjectionStarCover.ComponentStars.formula_center
assert_no_sorry ProjectionStarCover.ComponentStars.disjoint
assert_no_sorry ProjectionStarCover.ComponentStars.exists_component_equiv

/-- For all eligible radii on the given atlas diagonal, identify the actual
material sheets of the cut with the anchored stars, up to permutation. -/
theorem identify_sheets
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
    (hL : D.atlas.immersion ⁻¹' {p} ⊆ K) (C : D.atlas.ProjectionStarCover K) :
    let Y := ↥(D.atlas.immersion ⁻¹' {p})
    ∃ (i : Y → D.atlas.ι) (c : Y → K), (∀ q, c q ∈ C.centers ∧ C.formula (c q) p = q.val) ∧
      ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop,
        let X := (S (D.diag j)).position
        (∃ r, (S (D.diag j)).IsCoveringMaterialCut p a r n) ∧
        ∀ r, (S (D.diag j)).IsCoveringMaterialCut p a r n →
          ∀ (V : Opens D.atlas.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞),
          ∀ hV : D.atlas.immersion ⁻¹' {p} ⊆ V, X ⁻¹' closedBall p r ⊆ U →
          (∀ z : V, dist (X (g z).val) (D.atlas.immersion z.val) < a) →
          ∃ σ : Equiv.Perm Y, ∀ q, D.compSet (i (σ q)) j ∩ X ⁻¹' closedBall p r =
            C.materialPatch g (c q) ∩ X ⁻¹' closedBall p r ∧
            (σ q = q ↔ (g ⟨q.val, hV q.property⟩).val ∈ D.compSet (i q) j) := by
  intro Y
  obtain ⟨s⟩ := C.nonempty_componentStars hK
  obtain ⟨i, _, _, hk⟩ := D.exists_fiber_material_labels h hsel hp hθ hcuts
  refine ⟨i, s.center hL, fun q ↦ ⟨s.selected _, s.formula_center hL q⟩, ?_⟩
  filter_upwards [hk, Ioo_mem_nhdsGT (half_pos s.pos)] with a ha has
  filter_upwards [ha] with j hj
  intro X
  refine ⟨hj.1, ?_⟩
  intro r hr V U g hV hU hd
  obtain ⟨b, _, hb⟩ := hj.2 r hr
  obtain ⟨_, hf, _, _⟩ := hr.2.2.1
  let : Finite Y := Finite.of_surjective _ b.surjective
  obtain ⟨e, he⟩ := s.exists_component_equiv hL g hV hU
    (fun z ↦ (hd z).trans hr.1.1) (by linarith only [hr.1.2, has.2]) (Nat.card_congr b)
  refine ⟨e.trans b, fun q ↦ ⟨(hb (e q)).symm.trans (he q).2, ?_⟩⟩
  change b (e q) = q ↔ _
  have hx := (he q).1
  have hz := hx
  rw [hb] at hz
  constructor
  · intro hq
    rw [hq] at hz
    exact hz.1
  intro hq
  have hx' : (g ⟨q.val, hV q.property⟩).val ∈ materialComponent (b.symm q) := by
    rw [hb, b.apply_symm_apply]
    exact ⟨hq, hz.2⟩
  obtain ⟨v, hv, hvx⟩ := hx
  obtain ⟨w, hw, hwx⟩ := hx'
  have heq : v = w := Subtype.ext (hvx.trans hwx.symm)
  subst w
  exact (congrArg b (show e q = b.symm q from Eq.trans (Eq.symm hv) hw)).trans
    (b.apply_symm_apply q)

assert_no_sorry identify_sheets

end LeanGeometryTests.IlmanenMaterialComponentStars
