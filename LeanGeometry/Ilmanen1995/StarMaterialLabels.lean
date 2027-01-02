module

public import LeanGeometry.Ilmanen1995.MaterialComponentStars
public import LeanGeometry.Ilmanen1995.ExteriorAnchorLabels
public import LeanGeometry.Ilmanen1995.AtlasMaterialLabels
import Mathlib.Tactic.Linarith

/-! # The fixed stars recover the original sheet labels

Ilmanen (1995), pp. 23–24, (24). On the original diagonal, exterior
agreement identifies the permutation between the two component
labelings. The fixed stars cut out the original material components
over every sufficiently small eligible regular ball. The comparison,
the cut radius and the replacement disks can vary with the index.
-/

namespace LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

open Filter Function Metric Set TopologicalSpace MeasureTheory Topology ProperImmersedSurfaceSlice
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

/-- Choose the labels, stars and tolerance before varying the scales.
The restrictions of the original material sheets to the ball coincide
with the corresponding restrictions of the material stars. -/
public theorem exists_star_material_labels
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
          ∃ e : Y ≃ ConnectedComponents ↥(X ⁻¹' closedBall p r),
            ∀ q, materialComponent (e q) = D.compSet (i q) j ∩ X ⁻¹' closedBall p r ∧
              materialComponent (e q) = C.materialPatch g (c q) ∩ X ⁻¹' closedBall p r := by
  intro Y
  obtain ⟨s⟩ := C.nonempty_componentStars hK
  obtain ⟨i, hi, _, hk⟩ := D.exists_fiber_material_labels h hsel hp hθ hcuts
  obtain ⟨hf, _⟩ :=
    D.atlas.fiber_multiplicity_eq_density (D.fiber_finite p hp) (D.fiber_mult p hp)
  let : Finite Y := hf.to_subtype
  choose u hu using fun q : Y ↦ mem_iUnion.mp (hO q.property)
  choose δ hδ hj using fun q ↦ D.exists_anchor_label_tolerance (hi q).1 (ho (u q)) (hu q)
    (hl (u q)) hρ
  have hsmall : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ q, b < δ q := eventually_all.mpr fun q ↦
    (eventually_lt_nhds (hδ q)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hδ'⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin).and
    hsmall).exists
  refine ⟨i, s.center hL, fun q ↦ ⟨(hi q).1, s.selected _, s.mem _, s.formula_center hL q⟩,
    ε, hε, ?_⟩
  filter_upwards [hk, Ioo_mem_nhdsGT (half_pos s.pos), Ioo_mem_nhdsGT hε] with a ha has hae
  filter_upwards [ha, eventually_all.mpr hj] with j hcut hanchor
  intro X
  refine ⟨hcut.1, ?_⟩
  intro r hr V U g hV hU hd ι R hdisj hdiam hext
  have hV' : D.atlas.immersion ⁻¹' {p} ⊆ V := (preimage_mono
    (singleton_subset_iff.mpr (mem_ball_self hρ))).trans hV
  obtain ⟨b, _, hb⟩ := hcut.2 r hr
  obtain ⟨_, hfinite, _, _⟩ := hr.2.2.1
  obtain ⟨e, he⟩ := s.exists_component_equiv hL g hV' hU
    (fun z ↦ (hd z).trans hr.1.1) (by linarith only [hr.1.2, has.2]) (Nat.card_congr b)
  refine ⟨e, fun q ↦ ⟨?_, (he q).2⟩⟩
  have hq : (g ⟨q.val, hV' q.property⟩).val ∈ D.compSet (i q) j :=
    hanchor q g (by rw [show D.atlas.immersion q.val = p from q.property]; exact hV)
      (fun z ↦ (hd z).trans (hae.2.trans (hδ' q))) R hdisj
      (fun t x hx y hy ↦ (hdiam t x hx y hy).trans (hδ' q)) (hext _)
  have hx := (he q).1
  have hz := hx
  rw [hb] at hz
  have hx' : (g ⟨q.val, hV' q.property⟩).val ∈ materialComponent (b.symm q) := by
    rw [hb, b.apply_symm_apply]
    exact ⟨hq, hz.2⟩
  obtain ⟨v, hv, hvx⟩ := hx
  obtain ⟨w, hw, hwx⟩ := hx'
  have heq : v = w := Subtype.ext (hvx.trans hwx.symm)
  subst w
  have he' : e q = b.symm q := Eq.trans (Eq.symm hv) hw
  rw [he', hb, b.apply_symm_apply]

end LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData
