module

import LeanGeometry.Ilmanen1995.LabeledComponentFormula
import LeanGeometry.Ilmanen1995.ProjectionRestriction
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenLabeledComponentFormula

open LeanGeometry.Ilmanen1995 Filter Function Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M E N : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold}
    {S : A.ProjectionStarCover K} {X : M → E} {C O : Set E}
    {η κ : ℝ} {J : Type} {W : J → Set A.manifold} {L : J → Set M}

example (h : HasLabeledProjectedCut S X C O κ η W L) (x : X ⁻¹' C) (hx : X x.val ∉ O) :
    ∃ (V : Opens A.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞)
      (hB : X ⁻¹' C ⊆ U) (π : unitInterval × (X ⁻¹' C) → A.manifold),
      HasWholeProjectionOn S X C O g hB π η ∧
      (∀ᶠ z in 𝓝 x, (∀ u, π (1, z) ∈ W u → z.val ∈ L u) ∧
        π (0, z) = π (1, z) ∧
        ∀ i, z.val ∈ S.materialPatch g i → π (1, z) = S.formula i (X z.val)) ∧
      ∀ i j, (S.materialPatch g i ∩ S.materialPatch g j).Nonempty →
        EqOn (S.formula i) (S.formula j) (X '' (S.materialPatch g i ∪ S.materialPatch g j)) := by
  obtain ⟨_, _, V, U, g, hB, _, ⟨π, hp⟩, _⟩ := h
  refine ⟨V, U, g, hB, π, hp.whole, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, hc⟩ := hp
  exact ⟨hc.near_seam x (.inl hx), fun _ _ hij ↦ (hc.overlap hij).1⟩

example [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
    (h : HasLabeledProjectedCut S X C O κ η W L) (hle : η ≤ κ)
    {f : N → E} {Z : Opens N} (i : Diffeomorph IP IP A.manifold Z ∞)
    (hi : ∀ z, f (i z).val = A.immersion z) {Y : Opens M} {B : Opens N}
    (hy : (Y : Set M) = X ⁻¹' O) (hb : (B : Set N) = f ⁻¹' O) (hz : B ≤ Z) :
    ∃ e : Diffeomorph IP IP Y B ∞,
      IsLabeledProjectedRestriction S X C O (fun z ↦ (i z).val) Y (fun x ↦ (e x).val) κ η W L ∧
      ∀ x : Y, dist (X x.val) (f (e x).val) < 2 * κ := by
  obtain ⟨e, he⟩ := h.exists_restriction hle i hi hy hb hz
  exact ⟨e, he, (he.small hle).dist_lt hi (hy.subset.trans (preimage_mono h.2.1))⟩

open UnconditionalShrinkerAtlasData

assert_no_sorry IsWholeMaterialDiskFamily
assert_no_sorry HasMergedProjectionDisks.SubordinatesMaterialDisks
assert_no_sorry HasMergedProjectionDisks.exists_subordinate_material_disks
assert_no_sorry eventually_exists_labeled_disk_comparison
assert_no_sorry IsLabeledDiskComparison
assert_no_sorry HasLabeledWholeProjectionOn
assert_no_sorry HasLabeledWholeProjectionOn.mono
assert_no_sorry HasLabeledWholeProjectionOn.whole
assert_no_sorry IsLabeledDiskComparison.chart_disks
assert_no_sorry IsLabeledDiskComparison.chart_dist_lt
assert_no_sorry IsLabeledDiskComparison.active_disk
assert_no_sorry IsLabeledDiskComparison.overlap
assert_no_sorry IsLabeledDiskComparison.near_exterior
assert_no_sorry IsLabeledDiskComparison.near_seam
assert_no_sorry eventually_exists_labeled_whole_comparison
assert_no_sorry HasLabeledProjectedCut
assert_no_sorry HasLabeledProjectedCut.small
assert_no_sorry eventually_exists_labeled_projected_cut
assert_no_sorry IsProjectedRestrictionWith
assert_no_sorry IsLabeledProjectedRestriction
assert_no_sorry IsLabeledProjectedRestriction.small
assert_no_sorry HasLabeledProjectedCut.exists_restriction
assert_no_sorry exists_labeled_component_comparison

#print axioms exists_labeled_component_comparison
#print axioms HasLabeledProjectedCut.exists_restriction
#print axioms IsLabeledDiskComparison.active_disk
#print axioms IsLabeledDiskComparison.near_seam

end LeanGeometryTests.IlmanenLabeledComponentFormula
