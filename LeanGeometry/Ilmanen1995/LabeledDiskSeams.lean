module

public import LeanGeometry.Ilmanen1995.LabeledProjection
import Mathlib.Tactic.Linarith

/-! # Local formulas at and across the material seams

Ilmanen (1995), p. 24, (24). Both families consist of disks on the
material manifold. Their diameters are controlled after applying the
immersion. On each seam the first endpoint agrees locally with every
applicable fixed projection. All applicable material labels hold there.
-/

namespace LeanGeometry.Ilmanen1995.IsLabeledDiskComparison

open Filter Function Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold}
    {U : Opens M} {V : Opens A.manifold} {J ι β : Type}
    {S : A.ProjectionStarCover K} {X : M → E} {C O : Set E}
    {g : Diffeomorph IP IP V U ∞} {hB : X ⁻¹' C ⊆ U}
    {π : unitInterval × (X ⁻¹' C) → A.manifold} {η : ℝ}
    {W : J → Set A.manifold} {L : J → Set M}
    [Fintype ι] {T : ι → Opens A.manifold}
    [Fintype β] {D : β → Opens M} {P : β → Opens A.manifold}
    (h : IsLabeledDiskComparison S X C O g hB π η W L T D P)

include h

/-- The small disks in the gluing construction pull back to actual
material disks, with total ambient diameter bounded before merging. -/
public theorem chart_disks :
    Pairwise (Disjoint on fun i ↦ (materialDiskOpen g (T i) : Set M)) ∧
    (∀ i, Nonempty (Diffeomorph IP IP (materialDiskOpen g (T i)) CollaredRegion.modelDisk ∞) ∧
      Bornology.IsBounded (X '' (materialDiskOpen g (T i) : Set M))) ∧
    (∑ i, diam (X '' (materialDiskOpen g (T i) : Set M))) < η := by
  obtain ⟨c, s, hs, hsum, _, hd, ht, hb, _⟩ := h.charts
  have hball (i) : X '' (materialDiskOpen g (T i) : Set M) ⊆ ball (c i) (s i) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hy := (hb i (g.symm x) hx).2
    rwa [g.apply_symm_apply] at hy
  refine ⟨?_, ?_, lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦
    (Metric.diam_mono (hball i) isBounded_ball).trans (Metric.diam_ball (hs i).le)) hsum⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hj
    exact disjoint_left.mp (hd hij) hx ((mem_materialDiskOpen_iff g _ x).mp hj)
  intro i
  obtain ⟨hT, ⟨e⟩⟩ := ht i
  exact ⟨⟨(materialDiskDiffeomorph g _ hT).trans e⟩, isBounded_ball.subset (hball i)⟩

/-- Control in atlas coordinates for use with exterior label recovery. -/
public theorem chart_dist_lt {a : ℝ}
    (ha : ∀ z : V, dist (X (g z).val) (A.immersion z.val) < a) (i : ι)
    (x) (hx : x ∈ T i) (y) (hy : y ∈ T i) :
    dist (A.immersion x) (A.immersion y) < 2 * a + η := by
  obtain ⟨c, s, hs, hsum, _, _, ht, hb, _⟩ := h.charts
  let u : V := ⟨x, (ht i).1 hx⟩
  let v : V := ⟨y, (ht i).1 hy⟩
  have hlt := (Finset.single_le_sum (fun j _ ↦ mul_nonneg zero_le_two (hs j).le)
    (Finset.mem_univ i)).trans_lt hsum
  change dist (A.immersion u.val) (A.immersion v.val) < _
  linarith only [dist_triangle (A.immersion u.val) (X (g u).val) (A.immersion v.val),
    dist_triangle (X (g u).val) (c i) (A.immersion v.val),
    dist_triangle (c i) (X (g v).val) (A.immersion v.val),
    dist_comm (A.immersion u.val) (X (g u).val), dist_comm (c i) (X (g v).val),
    ha u, ha v, mem_ball.mp (hb i u hx).2, mem_ball.mp (hb i v hy).2, hlt]

/-- A connected family of points in a given chart disk need not exhaust
the replacement. The entire original chart disk and every one of its
tracks lie in a unique replacement whenever it meets the cut. -/
public theorem active_disk (i : ι)
    (hi : ((materialDiskOpen g (T i) : Set M) ∩ X ⁻¹' C).Nonempty) (hOC : O ⊆ C) :
    ∃! j, materialDiskOpen g (T i) ≤ D j ∧ T i ≤ P j ∧
      ∀ x : X ⁻¹' C, x.val ∈ materialDiskOpen g (T i) → ∀ t, π (t, x) ∈ P j := by
  obtain ⟨j, hj, hp⟩ := h.subordinate i hi
  refine ⟨j, ⟨hj, hp, ?_⟩, ?_⟩
  · intro x hx t
    have ha := (h.disks.2.2.2.2.2.2 j).2.2.2.2 (preimage_mono hOC) (Subset.rfl) t
    exact ha.2.le ⟨x, hj hx, rfl⟩
  rintro l ⟨hl, _⟩
  obtain ⟨x, hx, _⟩ := hi
  exact of_not_not fun hne ↦ disjoint_left.mp (h.disks.1 hne) (hl hx) (hj hx)

/-- The full time-zero projection on the cut equals both fixed formulas
on the union of any two overlapping material patches. -/
public theorem overlap {i j : K}
    (hij : (S.materialPatch g i ∩ S.materialPatch g j).Nonempty) :
    EqOn (S.formula i) (S.formula j) (X '' (S.materialPatch g i ∪ S.materialPatch g j)) ∧
    ∀ x : X ⁻¹' C, x.val ∈ S.materialPatch g i ∪ S.materialPatch g j →
      π (0, x) = S.formula i (X x.val) ∧ π (0, x) = S.formula j (X x.val) := by
  obtain ⟨H, hs, he⟩ := h.stars
  have heq := hs.eqOn_union (S.overlap_of_materialPatch_overlap g hij)
  refine ⟨heq, fun x hx ↦ ?_⟩
  have ha := heq (mem_image_of_mem X hx)
  rw [he, ← ha, and_self]
  rcases hx with hi | hj
  · exact (hs.on_patch i hi).2.1
  exact (hs.on_patch j hj).2.1.trans ha.symm

/-- A single neighborhood works for all labels and all star formulas,
including when the material point is on one of the disk boundaries. -/
public theorem near_exterior (x : X ⁻¹' C)
    (hx : ∀ i, x.val ∉ materialDiskOpen g (T i)) :
    ∀ᶠ z in 𝓝 x, (∀ u, π (1, z) ∈ W u → z.val ∈ L u) ∧
      π (0, z) = π (1, z) ∧
      ∀ i, z.val ∈ S.materialPatch g i → π (1, z) = S.formula i (X z.val) := by
  let f (z : X ⁻¹' C) := g.symm ⟨z.val, hB z.property⟩
  have hf : Continuous f := g.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  obtain ⟨H, hs, he⟩ := h.stars
  obtain ⟨_, _, _, _, _, _, _, _, _, h1, _⟩ := h.charts
  have hxt : ∀ i, (f x).val ∉ T i :=
    fun i hi ↦ hx i ((mem_materialDiskOpen_iff g _ ⟨_, hB x.property⟩).mpr hi)
  filter_upwards [hf.continuousAt.eventually (h.exterior _ hxt)] with z hz
  have hg : (g (f z)).val = z.val := congrArg Subtype.val (g.apply_symm_apply _)
  have hz1 : π (1, z) = (f z).val := h1 z
  have hz0 : π (0, z) = (f z).val := by
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp (S.cover (hs.subset (f z).property))
    rw [he, hs.zero]
    exact (S.on_window i _ (S.closure_patch_subset i (subset_closure hi)) _
      (mem_ball.mpr (hs.close (f z)))).2.2.2.2.2 hz.2
  refine ⟨fun u hu ↦ hg ▸ hz.1 u (hz1 ▸ hu), hz0.trans hz1.symm, ?_⟩
  intro i hi
  rw [hz1, ← hz0, he]
  exact (hs.on_patch i hi).2.1

omit h [ChartedSpace (ℝ × ℝ) M] in
private theorem frontier_exterior {α : Type} (D : α → Opens M)
    (hd : Pairwise (Disjoint on fun i ↦ (D i : Set M)))
    {j : α} {x : M} (hx : x ∈ frontier (D j : Set M)) : ∀ i, x ∉ D i := by
  intro i
  by_cases he : j = i
  · subst i
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr (D j).isOpen) hx
  exact disjoint_left.mp ((hd he).frontier_left (D i).isOpen) hx

/-- This also applies to the material boundary of the cut. -/
public theorem near_seam (x : X ⁻¹' C)
    (hx : X x.val ∉ O ∨ (∃ i, x.val ∈ frontier (materialDiskOpen g (T i) : Set M)) ∨
      (∃ j, x.val ∈ frontier (D j : Set M))) :
    ∀ᶠ z in 𝓝 x, (∀ u, π (1, z) ∈ W u → z.val ∈ L u) ∧
      π (0, z) = π (1, z) ∧
      ∀ i, z.val ∈ S.materialPatch g i → π (1, z) = S.formula i (X z.val) := by
  apply h.near_exterior x
  rintro i hi
  obtain ⟨j, hj, _⟩ := h.subordinate i ⟨x.val, hi, x.property⟩
  rcases hx with hO | ⟨k, hk⟩ | ⟨k, hk⟩
  · exact hO ((h.disks.2.2.2.2.2.2 j).2.1 (hj hi))
  · exact frontier_exterior _ h.chart_disks.1 hk i hi
  exact frontier_exterior _ h.disks.1 hk j (hj hi)

end LeanGeometry.Ilmanen1995.IsLabeledDiskComparison
