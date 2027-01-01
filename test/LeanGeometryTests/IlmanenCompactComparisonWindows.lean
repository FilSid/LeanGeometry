module

import LeanGeometry.Ilmanen1995.CompactComparisonWindows
import LeanGeometry.Ilmanen1995.LargeImageNeighborhood
import LeanGeometry.Ilmanen1995.BlowupChartAtlasOverlap
import Mathlib.Util.AssertNoSorry

/-! # Simultaneous comparison for every admissible slice on the regular atlas -/

open LeanGeometry.Ilmanen1995 Metric Set MeasureTheory

example {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q Z : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {cap : E → ℝ} {a b δ : ℝ} (H : ExcisedSliceBuffer Q cap Z a b δ) (hQ : IsClosed Q) :
    ∃ U K' K₀ Kbig Kplus : Set E, ∃ μ : ℝ, IsOpen U ∧
      {z | dist z 0 ∈ Icc a b} ⊆ U ∧ (∀ q ∈ Z, {z | dist z q ∈ Icc (δ / 2) δ} ⊆ U) ∧
      (∀ R ∈ Ioo a b, ∀ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) →
        (closedBall 0 R \ ⋃ q ∈ Q, ball q (r q)) ⊆ U ∧
        (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) ⊆ U) ∧
      closure U ⊆ interior K' ∧ IsCompact K' ∧ K' ⊆ interior K₀ ∧
      0 < μ ∧ thickening μ K₀ ⊆ interior Kbig ∧ IsCompact Kbig ∧
      thickening μ Kbig ⊆ Kplus ∧ IsCompact Kplus ∧ Kplus ⊆ Qᶜ ∧
      ∃ V : Set D.atlas.manifold, IsOpen V ∧ D.atlas.immersion ⁻¹' K' ⊆ V ∧
        V ⊆ D.atlas.immersion ⁻¹' interior K₀ ∧ ∃ d : ℝ, 0 < d ∧
          ∀ {m : ℕ} (T : Fin m → Set D.atlas.manifold), (∀ i, IsPreconnected (T i)) →
            (∀ i, (T i ∩ V).Nonempty) → ∀ y ∈ V ∪ ⋃ i, T i, ∀ c : E,
              ¬ connectedComponentIn (V ∪ ⋃ i, T i) y ⊆ D.atlas.immersion ⁻¹' closedBall c d := by
  obtain ⟨K, hK, hKQ, ho, hi, hcuts⟩ := H.exists_compact_comparison_set
  obtain ⟨U, K', K₀, Kbig, Kplus, μ, hU, hKU, hcl, hK', hsub, hμ, hbig, hc, hplus, hp, hs⟩ :=
    exists_compact_comparison_windows hK hKQ hQ
  refine ⟨U, K', K₀, Kbig, Kplus, μ, hU, ho.trans hKU, fun q hq ↦ (hi q hq).trans hKU,
    ?_, hcl, hK', hsub, hμ, hbig, hc, hplus, hp, hs, ?_⟩
  · intro R hR r hr
    obtain ⟨_, _, hclosed, hopen⟩ := hcuts R hR r (fun q hq ↦ hr q (H.subset hq))
    exact ⟨hclosed.trans hKU, hopen.trans hKU⟩
  · have hsafe : K' ⊆ Qᶜ :=
      calc
        K' ⊆ K₀ := hsub.trans interior_subset
        _ ⊆ Kbig := (self_subset_thickening hμ _).trans (hbig.trans interior_subset)
        _ ⊆ Kplus := (self_subset_thickening hμ _).trans hplus
        _ ⊆ Qᶜ := hs
    obtain ⟨V, hv, h1, h2, d, hd, hlarge⟩ :=
      D.atlas.exists_largeImageNeighborhood (D.isCompact_preimage K' hK' hsafe)
        (isOpen_interior.preimage D.atlas.continuous_immersion) (preimage_mono hsub)
    exact ⟨V, hv, h1, h2, d, hd, fun T ↦ hlarge T⟩

assert_no_sorry LeanGeometry.Ilmanen1995.exists_compact_comparison_windows
assert_no_sorry LeanGeometry.Ilmanen1995.ExcisedSliceBuffer.exists_compact_comparison_set
