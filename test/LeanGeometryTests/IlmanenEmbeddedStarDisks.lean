module

import LeanGeometry.Ilmanen1995.EmbeddedStarDisks
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenEmbeddedStarDisks

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
open Manifold Set TopologicalSpace
open scoped ContDiff
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

assert_no_sorry ProjectionStarCover.exists_connected_patch_radius
assert_no_sorry ProjectionStarCover.isSmoothEmbedding_of_subset_window
assert_no_sorry ProjectionStarCover.exists_embedded_disk_radius
assert_no_sorry ProjectionStarCover.exists_material_embedded_disk
assert_no_sorry ProjectionStarCover.exists_merged_embedding_radius

/-- Prescribe one budget before performing the simultaneous disk merger.
For every merged disk inside the comparison the smooth replacement image
is precisely the ambient image obtained from one fixed projection formula. -/
theorem merged_disk_images
    {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold IP ∞ M]
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold}
    (C : A.ProjectionStarCover K) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ η ∈ Set.Ioc (0 : ℝ) ε, ∃ δ > 0, ∀ {V : Opens A.manifold} {U : Opens M}
      {X : M → E} {F : A.manifold → E} {g : Diffeomorph IP IP V U ∞}
      {H : unitInterval × V → A.manifold} {ι : Type} [Fintype ι]
      {T : ι → Opens A.manifold} {s : ι → ℝ} {b : ι → A.manifold} {L : ℝ},
      (∑ i, L * s i) < δ → HasMaterialProjectionStars C X g H →
      IsCoveredProjection A F V T s b L H →
      ∃ (α : Type) (_ : Fintype α) (P : α → Opens A.manifold) (d : α → ℝ) (τ : ι → α),
        HasMergedProjectionDisks A V T H P d τ η ∧ ∀ j, P j ≤ V →
          ∃ i ∈ C.centers, closure (P j : Set A.manifold) ⊆ C.patch i ∧
            ∃ (D : Opens M) (hD : D ≤ U), Nonempty (Diffeomorph IP IP D CollaredRegion.modelDisk ∞) ∧
              (D : Set M) = Subtype.val '' ((fun x : U ↦ (g.symm x).val) ⁻¹' (P j : Set A.manifold)) ∧
              let Y := fun x : D ↦ A.immersion (g.symm ⟨x.val, hD x.property⟩).val
              IsSmoothEmbedding IP 𝓘(ℝ, E) ∞ Y ∧
              range Y = A.immersion '' (C.formula i '' (X '' (D : Set M))) := by
  obtain ⟨r, hr, h⟩ := C.exists_merged_embedding_radius (M := M) hK
  obtain ⟨δ, hδ, hm⟩ := A.exists_merged_projection_tolerance hK (lt_min hr hε)
  refine ⟨min r ε, ⟨lt_min hr hε, min_le_right _ _⟩, δ, hδ, ?_⟩
  intro V U X F g H ι _ T s b L hs hstars hp
  obtain ⟨α, _, P, d, τ, hmerged⟩ := hm hstars.subset hs hp
  refine ⟨α, inferInstance, P, d, τ, hmerged, ?_⟩
  intro j hj
  obtain ⟨i, hi, hsub, _, D, hD, e, hdisk, heq, _, he, hform, hemb, hraw⟩ :=
    h (min_le_left _ _) hstars hp hmerged j hj
  refine ⟨i, hi, hsub, D, hD, hdisk, heq, ?_⟩
  intro Y
  have hY : Y = fun x : D ↦ A.immersion (e x).val :=
    funext fun x ↦ congrArg A.immersion (he x).symm
  rw [hY, hform]
  exact ⟨hemb, hraw⟩

assert_no_sorry merged_disk_images

end LeanGeometryTests.IlmanenEmbeddedStarDisks
