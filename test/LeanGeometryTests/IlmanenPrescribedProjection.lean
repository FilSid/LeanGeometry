module

import LeanGeometry.Ilmanen1995.LabeledComponentFormula
import LeanGeometry.Ilmanen1995.PrescribedDiskFormula
import LeanGeometry.Ilmanen1995.PrescribedProjectionSequence
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenPrescribedProjection

open LeanGeometry.Ilmanen1995 Filter Function Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M E N : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold}
    {S : A.ProjectionStarCover K} {X : M → E} {C O : Set E}
    {η κ : ℝ} {J γ : Type} {W : J → Set A.manifold} {L : J → Set M}
    {B : γ → Set M}

example (h : HasPrescribedProjectedCut S X C O κ η W L B)
    (x : M) (hx : X x ∈ C \ O) : ∀ i, x ∉ B i := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, hp⟩, _⟩ := h
  exact fun i hi ↦ hx.2 (hp.avoids_boundary i ⟨x, hi, hx.1⟩ hi)

example [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
    (h : HasPrescribedProjectedCut S X C O κ η W L B) (hle : η ≤ κ)
    {f : N → E} {Z : Opens N} (i : Diffeomorph IP IP A.manifold Z ∞)
    (hi : ∀ z, f (i z).val = A.immersion z) {Y : Opens M} {V : Opens N}
    (hy : (Y : Set M) = X ⁻¹' O) (hv : (V : Set N) = f ⁻¹' O) (hz : V ≤ Z) :
    ∃ e : Diffeomorph IP IP Y V ∞,
      IsPrescribedProjectedRestriction S X C O (fun z ↦ (i z).val) Y (fun x ↦ (e x).val) κ η W L B ∧
      ∀ x : Y, dist (X x.val) (f (e x).val) < 2 * κ := by
  obtain ⟨e, he⟩ := h.exists_restriction hle i hi hy hv hz
  exact ⟨e, he, (he.labeled.small hle).dist_lt hi (hy.subset.trans (preimage_mono h.2.1))⟩

example {U : Opens M} {V : Opens A.manifold} {g : Diffeomorph IP IP V U ∞}
    {hB : X ⁻¹' C ⊆ U} {π : unitInterval × (X ⁻¹' C) → A.manifold}
    (h : HasPrescribedWholeProjectionOn S X C O g hB π η W L B) (hOC : O ⊆ C)
    (i : γ) (hi : (B i ∩ X ⁻¹' C).Nonempty) :
    ∃ (D : Opens M) (P : Opens A.manifold), B i ⊆ D ∧
      (fun x : X ⁻¹' C ↦ π (0, x)) '' (Subtype.val ⁻¹' (D : Set M)) = P ∧
      (∀ x : X ⁻¹' C, x.val ∈ B i → ∀ t, π (t, x) ∈ P) ∧
      ∃ e : Diffeomorph IP IP D P ∞, ∀ x : X ⁻¹' C, ∀ hx : x.val ∈ D,
        (e ⟨x.val, hx⟩).val = π (1, x) := by
  obtain ⟨_, _, _, _, _, D, P, _, ha⟩ := h.assignment hOC
  obtain ⟨j, ⟨hj, _, hraw, htrack, he⟩, _⟩ := ha i hi
  exact ⟨D j, P j, hj, hraw, htrack, he⟩

open UnconditionalShrinkerAtlasData

assert_no_sorry ControlledSheetProjection.dist_project_le_of_connected
assert_no_sorry ControlledSheetProjection.exists_prescribed_merge_tolerance
assert_no_sorry HasMergedProjectionDisks.exists_active_material_disks
assert_no_sorry HasPrescribedWholeProjectionOn
assert_no_sorry HasPrescribedWholeProjectionOn.labeled
assert_no_sorry HasPrescribedWholeProjectionOn.mono
assert_no_sorry HasPrescribedWholeProjectionOn.avoids_boundary
assert_no_sorry HasPrescribedWholeProjectionOn.assignment
assert_no_sorry IsLabeledDiskComparison.exists_disk_formula_radius
assert_no_sorry eventually_exists_controlled_disk_comparison
assert_no_sorry eventually_exists_prescribed_whole_comparison
assert_no_sorry HasPrescribedProjectedCut
assert_no_sorry HasPrescribedProjectedCut.labeled
assert_no_sorry eventually_exists_prescribed_projected_cut
assert_no_sorry IsPrescribedProjectedRestriction
assert_no_sorry IsPrescribedProjectedRestriction.labeled
assert_no_sorry HasPrescribedProjectedCut.exists_restriction
assert_no_sorry exists_prescribed_component_comparison
assert_no_sorry exists_prescribed_projection_sequence


end LeanGeometryTests.IlmanenPrescribedProjection
