module

import LeanGeometry.Ilmanen1995.ExteriorAnchorLabels
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenExteriorAnchorLabels

open LeanGeometry.Ilmanen1995
open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

assert_no_sorry UnconditionalShrinkerAtlasData.exists_anchor_label_tolerance

/-- The label condition at every point of the fiber follows simultaneously
from the exterior agreement used in the filled comparison. -/
theorem fiber_anchor_agreement
    {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q) {p : E} {ρ : ℝ} (hρ : 0 < ρ)
    [Finite ↥(D.atlas.immersion ⁻¹' {p})]
    (i : ↥(D.atlas.immersion ⁻¹' {p}) → D.atlas.ι) (hi : ∀ q, q.val ∈ range (D.atlas.ιMap (i q)))
    {J : Type} (O : J → Set D.atlas.manifold) (j : J → D.atlas.ι) (ho : ∀ t, IsOpen (O t))
    (hO : D.atlas.immersion ⁻¹' {p} ⊆ ⋃ t, O t)
    (hj : ∀ t, O t ⊆ range (D.atlas.ιMap (j t))) :
    ∃ ε > 0, ∀ᶠ k in atTop,
      ∀ {V : Opens D.atlas.manifold} {U : Opens M} (g : Diffeomorph IP IP V U ∞)
        (_hV : D.atlas.immersion ⁻¹' ball p ρ ⊆ V),
      (∀ y : V, dist ((S (D.diag k)).position (g y).val) (D.atlas.immersion y.val) < ε) →
      ∀ {ι : Type} (T : ι → Opens D.atlas.manifold),
        Pairwise (Disjoint on fun t ↦ (T t : Set D.atlas.manifold)) →
        (∀ t, ∀ y ∈ T t, ∀ z ∈ T t, dist (D.atlas.immersion y) (D.atlas.immersion z) < ε) →
        (∀ t, ∀ y : V, y.val ∈ O t → (∀ u, y.val ∉ T u) → (g y).val ∈ D.compSet (j t) k) →
        ∀ (q : ↥(D.atlas.immersion ⁻¹' {p})) (hq : q.val ∈ V),
          (g ⟨q.val, hq⟩).val ∈ D.compSet (i q) k := by
  choose t ht using fun q : ↥(D.atlas.immersion ⁻¹' {p}) ↦ mem_iUnion.mp (hO q.property)
  choose δ hδ hk using fun q ↦ D.exists_anchor_label_tolerance (hi q) (ho (t q)) (ht q)
    (hj (t q)) hρ
  have hsmall : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ q, b < δ q := eventually_all.mpr fun q ↦
    (eventually_lt_nhds (hδ q)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, he⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin).and
    hsmall).exists
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_all.mpr hk] with k h
  intro V U g hV hd ι T hp hdiam hlabel q _
  exact h q g (by rw [show D.atlas.immersion q.val = p from q.property]; exact hV)
    (fun y ↦ (hd y).trans (he q)) T hp
    (fun u y hy z hz ↦ (hdiam u y hy z hz).trans (he q)) (hlabel _)

assert_no_sorry fiber_anchor_agreement

end LeanGeometryTests.IlmanenExteriorAnchorLabels
