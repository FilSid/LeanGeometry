module

import LeanGeometry.Ilmanen1995.MergedTrackDisks
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenMergedTrackDisks

open LeanGeometry.Ilmanen1995
open Function Metric Set TopologicalSpace Topology

assert_no_sorry EmbeddedShrinkerChartAtlas.exists_short_disk_cover_of_connected
assert_no_sorry CollaredRegion.HasShortDiskCover.image_eq

-- The disks in the domain of the labels have the required raw image,
-- with one budget independent of the number of connected track sets.
example {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] (A : EmbeddedShrinkerChartAtlas E)
    {K : Set A.manifold} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (ι : Type) [Fintype ι] (b : ι → A.manifold) (r : ι → ℝ)
        (W : ι → Set A.manifold), (∀ i, b i ∈ K) → (∀ i, 0 < r i) → (∑ i, r i) < δ →
      (∀ i, IsPreconnected (W i) ∧ b i ∈ W i ∧
        W i ⊆ A.immersion ⁻¹' ball (A.immersion (b i)) (r i)) →
      ∃ (α : Type) (_ : Fintype α) (T : α → Opens A.manifold) (d : α → ℝ),
        (∑ i, d i) < η ∧ (∀ i, ∃! j, W i ⊆ T j) ∧
        (∀ i, ∀ y ∈ T i, ∀ z ∈ T i, dist (A.immersion y) (A.immersion z) ≤ d i) ∧
        ∀ (f : X → A.manifold) (H : unitInterval × X → A.manifold),
          IsEmbedding f → Continuous H → (∀ x, H (1, x) = f x) →
          (∀ x t, H (t, x) ≠ f x → ∃ i, f x ∈ W i ∧ H (t, x) ∈ W i) →
          ∀ j, (T j : Set A.manifold) ⊆ range f →
            (fun x ↦ H (0, x)) '' (f ⁻¹' (T j : Set A.manifold)) = (T j : Set A.manifold) := by
  obtain ⟨δ, hδ, h⟩ := A.exists_short_disk_cover_of_connected hK hη
  refine ⟨δ, hδ, ?_⟩
  intro ι _ b r W hb hr hs hW
  obtain ⟨α, _, T, a, d, hT, hu⟩ := h ι b r W hb hr hs hW
  refine ⟨α, inferInstance, T, d, hT.total, hu, hT.diameter, ?_⟩
  intro f H hf hc he hm j hj
  refine hT.image_eq hf hc he ?_ j hj 0
  intro x t hne
  obtain ⟨i, h₁, h₂⟩ := hm x t hne
  exact ⟨mem_iUnion.mpr ⟨i, h₁⟩, mem_iUnion.mpr ⟨i, h₂⟩⟩

end LeanGeometryTests.IlmanenMergedTrackDisks
