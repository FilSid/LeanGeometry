module

import LeanGeometry.Ilmanen1995.LargeImageNeighborhood
import LeanGeometry.Ilmanen1995.BlowupChartAtlasOverlap
import Mathlib.Util.AssertNoSorry

/-! # Large component images on the selected shrinker atlas -/

open LeanGeometry.Ilmanen1995 Metric Set MeasureTheory

example {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ)
    {U : Set D.atlas.manifold} (hU : IsOpen U) (hsub : D.atlas.immersion ⁻¹' K ⊆ U) :
    ∃ V : Set D.atlas.manifold, IsOpen V ∧ D.atlas.immersion ⁻¹' K ⊆ V ∧ V ⊆ U ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ {m : ℕ} (T : Fin m → Set D.atlas.manifold),
        (∀ i, IsOpen (T i) ∧ IsConnected (T i)) → (∀ i, (T i ∩ V).Nonempty) →
        ∀ y ∈ V ∪ ⋃ i, T i, ∀ c : E, ∃ z ∈ connectedComponentIn (V ∪ ⋃ i, T i) y,
          δ < dist (D.atlas.immersion z) c := by
  obtain ⟨V, ho, hs, hv, δ, hδ, hlarge⟩ :=
    D.atlas.exists_largeImageNeighborhood (D.isCompact_preimage K hK hKQ) hU hsub
  refine ⟨V, ho, hs, hv, δ, hδ, ?_⟩
  intro m T hT hmeet y hy c
  obtain ⟨z, hz, hzc⟩ := not_subset.mp
    (hlarge T (fun i ↦ (hT i).2.isPreconnected) hmeet y hy c)
  exact ⟨z, hz, lt_of_not_ge fun h ↦ hzc (mem_closedBall.mpr h)⟩

assert_no_sorry LeanGeometry.Ilmanen1995.exists_largeImageNeighborhood
assert_no_sorry LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas.immersion_image_nontrivial
assert_no_sorry LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas.exists_largeImageNeighborhood
