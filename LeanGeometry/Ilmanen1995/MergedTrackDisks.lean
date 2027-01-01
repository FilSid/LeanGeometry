module

public import LeanGeometry.Ilmanen1995.ConnectedAtlasCover
public import LeanGeometry.Ilmanen1995.ShortDiskCover
public import LeanGeometry.Ilmanen1995.ProjectionTrackDisks
import Mathlib.Tactic.Positivity

/-! # Merging the full tracks in the labelled atlas

Ilmanen (1995), §4, p. 24. Cover a finite family of connected sets of
small total ambient radius. A single input set can contain all positions
of one replacement disk during the deformation, including its two endpoint
images. Distinct sheets are distinguished throughout this construction.
-/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set TopologicalSpace Topology
open scoped Classical ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open CollaredRegion in
/-- Given the anchors on one compact part of the parameter surface, a small
sum of ambient radii yields a disjoint cover by smoothly parameterized disks
with small total diameter and small total speed bounds. -/
public theorem EmbeddedShrinkerChartAtlas.exists_short_disk_cover_of_connected
    (A : EmbeddedShrinkerChartAtlas E) {K : Set A.manifold} (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (ι : Type) [Fintype ι] (b : ι → A.manifold) (r : ι → ℝ)
        (W : ι → Set A.manifold), (∀ i, b i ∈ K) → (∀ i, 0 < r i) → (∑ i, r i) < δ →
      (∀ i, IsPreconnected (W i) ∧ b i ∈ W i ∧
        W i ⊆ A.immersion ⁻¹' ball (A.immersion (b i)) (r i)) →
      ∃ (α : Type) (_ : Fintype α) (T : α → Opens A.manifold)
        (a : α → OpenPartialHomeomorph A.manifold ℂ) (d : α → ℝ),
        HasShortDiskCover A.immersion (⋃ i, W i) T a d η ∧
        ∀ i, ∃! j, W i ⊆ T j := by
  obtain ⟨m, e, Z, L, ρ, he, he', hZ, ht, hL, hρ, hc⟩ := A.exists_connected_chart_cover hK
  obtain ⟨ξ, hξ, hmerge⟩ :=
    exists_short_disk_cover e he he' Z hZ ht A.immersion A.contMDiff_immersion hη
  have hLp : 0 < L := zero_lt_one.trans_le hL
  refine ⟨min ρ (ξ / L), lt_min hρ (div_pos hξ hLp), ?_⟩
  intro ι _ b r W hb hr hsum hW
  have hr' (i : ι) : r i < ρ := lt_of_le_of_lt
    (Finset.single_le_sum (f := r) (fun j _ ↦ (hr j).le) (Finset.mem_univ i))
    (lt_min_iff.mp hsum).1
  choose j _ hsub hcov using fun i ↦
    hc _ (hb i) _ (hr i) (hr' i) _ (hW i).1 (hW i).2.1 (hW i).2.2
  have htot : ∑ i, L * r i < ξ := by
    rw [← Finset.mul_sum]
    exact (lt_div_iff₀' hLp).mp (lt_min_iff.mp hsum).2
  obtain ⟨α, _, T, a, d, h⟩ := hmerge ι j (fun i ↦ e (j i) (b i)) (fun i ↦ L * r i)
    (fun i ↦ ⟨(mul_pos hLp (hr i)).le, hsub i⟩) htot _ (iUnion_mono hcov)
  refine ⟨α, inferInstance, T, a, d, h, ?_⟩
  intro i
  have hi : W i ⊆ ⋃ j, (T j : Set A.manifold) := (subset_iUnion W i).trans h.cover
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hi (hW i).2.1)
  refine ⟨j, subset_patch_of_preconnected (fun l ↦ (T l).isOpen) h.disjoint
    (hW i).1 hi ⟨b i, (hW i).2.1, hj⟩, ?_⟩
  intro k hk
  by_contra hne
  exact disjoint_left.mp (h.disjoint hne) (hk (hW i).2.1) hj

namespace CollaredRegion.HasShortDiskCover

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {Y ι : Type} {X : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (ℝ × ℝ) Y] [Fintype ι] {G : Y → E'} {W : Set Y}
    {T : ι → Opens Y} {a : ι → OpenPartialHomeomorph Y ℂ} {d : ι → ℝ} {η : ℝ}

/-- The raw image, the replacement image and all intermediate images of each
disk inside the comparison domain coincide. No injectivity of a time slice
of the homotopy is required. -/
public theorem image_eq (h : HasShortDiskCover G W T a d η)
    {f : X → Y} (hf : IsEmbedding f) {H : unitInterval × X → Y}
    (hc : Continuous H) (he : ∀ x, H (1, x) = f x)
    (hmove : ∀ x t, H (t, x) ≠ f x → f x ∈ W ∧ H (t, x) ∈ W)
    (i : ι) (hi : (T i : Set Y) ⊆ range f) (t : unitInterval) :
    (fun x ↦ H (t, x)) '' (f ⁻¹' (T i : Set Y)) = (T i : Set Y) := by
  refine homotopy_disk_image_eq hf hc he (fun j ↦ (T j : Set Y)) (fun j ↦ (T j).isOpen)
    h.disjoint i (a i) (h.source i) (by norm_num) (h.target i)
    (by norm_num : (1 : ℝ) < 9 / 4) hi ?_ ?_ t
  · intro x hx u
    by_cases hxu : H (u, x) = f x
    · exact mem_iUnion.mpr ⟨i, hxu.symm ▸ hx⟩
    exact h.cover (hmove x u hxu).2
  · intro x hx hc u
    by_contra hn
    exact hc.not_ge (h.core i _ hx (hmove x u hn).1)

end CollaredRegion.HasShortDiskCover

end LeanGeometry.Ilmanen1995
