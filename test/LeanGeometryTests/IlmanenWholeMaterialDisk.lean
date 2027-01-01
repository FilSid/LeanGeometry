module

import LeanGeometry.Ilmanen1995.WholeMaterialDisk
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenWholeMaterialDisk

open LeanGeometry.Ilmanen1995
open Metric Set TopologicalSpace
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

assert_no_sorry materialDiskOpen
assert_no_sorry materialDiskOpen_le
assert_no_sorry mem_materialDiskOpen_iff
assert_no_sorry materialDiskDiffeomorph
assert_no_sorry materialDiskDiffeomorph_apply
assert_no_sorry materialDiskDiffeomorph_symm_apply
assert_no_sorry materialDiskOpen_image_eq
assert_no_sorry whole_material_disk
assert_no_sorry whole_material_disk_of_ball
assert_no_sorry HasMergedProjectionDisks.mem_iff
assert_no_sorry HasMergedProjectionDisks.material_preimage_eq
assert_no_sorry HasMergedProjectionDisks.material_cut_image

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U Y : Opens M}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {ι α : Type} [Fintype α] {V : Opens A.manifold}
    {F : A.manifold → E} {T : ι → Opens A.manifold} {s : ι → ℝ}
    {b : ι → A.manifold} {L η : ℝ} {H : unitInterval × V → A.manifold}
    {P : α → Opens A.manifold} {d : α → ℝ} {τ : ι → α}
    {X : M → E} {C O : Set E} {c : E} {r : ℝ}

/-- Test the cut restriction starting with a point in the raw image.
The same open disk in the original manifold works for both cuts. -/
theorem disk_from_raw_image (h : HasMergedProjectionDisks A V T H P d τ η)
    (hp : IsCoveredProjection A F V T s b L H) (g : Diffeomorph IP IP V U ∞)
    (j : α) (hj : P j ≤ V) (hB : X ⁻¹' C ⊆ U)
    (hC : IsClosed C) (hO : IsOpen O) (hOC : O ⊆ C) (hY : (Y : Set M) = X ⁻¹' O)
    (havoid : ∀ z ∈ C \ O, z ∉ closedBall c r)
    (he : ∀ y : V, F y.val = X (g y).val)
    (hball : ∀ y ∈ P j, F y ∈ ball c r)
    (hmeet : ∃ x : X ⁻¹' C, H (0, g.symm ⟨x.val, hB x.property⟩) ∈ P j) :
    let π := fun t (x : X ⁻¹' C) ↦ H (t, g.symm ⟨x.val, hB x.property⟩)
    ∃ (D : Opens M) (hD : D ≤ U) (e : Diffeomorph IP IP D (P j) ∞),
      D ≤ Y ∧ Nonempty (Diffeomorph IP IP D CollaredRegion.modelDisk ∞) ∧
      (∀ x : D, (e x).val = (g.symm ⟨x.val, hD x.property⟩).val) ∧
      (∀ y : P j, (e.symm y).val = (g ⟨y.val, hj y.property⟩).val) ∧
      (π 0 ⁻¹' (P j : Set A.manifold) = Subtype.val ⁻¹' (D : Set M)) ∧
      (π 0 '' (Subtype.val ⁻¹' (D : Set M)) = (P j : Set A.manifold)) ∧
      ∀ t, (fun x : Y ↦ π t ⟨x.val, hOC (hY.le x.property)⟩) ''
        (Subtype.val ⁻¹' (D : Set M)) = π 0 '' (Subtype.val ⁻¹' (D : Set M)) := by
  intro π
  obtain ⟨x, hx⟩ := hmeet
  obtain ⟨hsub, him⟩ := h.material_cut_image hp g j hj hB hC hO hOC havoid
    (fun y hy ↦ (he y) ▸ hball _ hy) ⟨x, (h.mem_iff hp j 0 _).mp hx⟩
  obtain ⟨_, _, hcov, _⟩ := h.cover
  obtain ⟨m⟩ := hcov.disk j
  have hraw := him (preimage_mono hOC) (Subset.refl _) 0
  refine ⟨materialDiskOpen g (P j), materialDiskOpen_le g (P j),
    materialDiskDiffeomorph g (P j) hj, hsub.trans hY.ge,
    ⟨(materialDiskDiffeomorph g (P j) hj).trans m⟩,
    materialDiskDiffeomorph_apply g (P j) hj, materialDiskDiffeomorph_symm_apply g (P j) hj,
    h.material_preimage_eq hp g j hB 0, hraw, ?_⟩
  intro t
  exact (him hY.ge (hY.le.trans (preimage_mono hOC)) t).trans hraw.symm

assert_no_sorry disk_from_raw_image

end LeanGeometryTests.IlmanenWholeMaterialDisk
