module

import LeanGeometry.Ilmanen1995.FilledMaterialDisks
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenFilledMaterialDisks

open LeanGeometry.Ilmanen1995
open Function Manifold Metric Set TopologicalSpace
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

assert_no_sorry HasWholeMaterialDisks.filling

variable {M T : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U Y : Opens M}
    [TopologicalSpace T] [ChartedSpace (ℝ × ℝ) T] [IsManifold IP ∞ T] {W : Opens T}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {V : Opens A.manifold}
    {X : M → E} {C O : Set E} {η : ℝ} {f : Diffeomorph IP IP U V ∞} {hB : X ⁻¹' C ⊆ U}
    {π : unitInterval × (X ⁻¹' C) → A.manifold}

/-- Use the actual time-zero image on the closed cut as target. The interior
slide has exactly this image, with the prescribed diffeomorphism at time one. -/
theorem included_raw_image (h : HasWholeMaterialDisks A X C O f hB π η) {G : T → E}
    (i : Diffeomorph IP IP A.manifold W ∞) (hi : ∀ z, G (i z).val = A.immersion z)
    (hy : (Y : Set M) = X ⁻¹' O) (hOC : O ⊆ C) :
    let H := fun t x ↦ (i (π (t, x))).val
    let a := fun x : Y ↦ (⟨x.val, hOC (hy.le x.property)⟩ : X ⁻¹' C)
    ∃ (β : Type) (_ : Fintype β) (D : β → Opens M) (Q : β → Opens T),
      Pairwise (Disjoint on fun j ↦ (Q j : Set T)) ∧
      (∑ j, Metric.diam (G '' (Q j : Set T))) < η ∧
      ∀ j, IsSmoothEmbedding IP 𝓘(ℝ, E) ∞ (fun y : Q j ↦ G y.val) ∧
        ∃ (hD : D j ≤ Y) (e : Diffeomorph IP IP (D j) (Q j) ∞),
        (∀ x : D j, (e x).val = H 1 (a ⟨x.val, hD x.property⟩)) ∧
        (Q j : Set T) = H 0 '' (Subtype.val ⁻¹' (D j : Set M)) ∧
        ∀ t, (H t ∘ a) '' (Subtype.val ⁻¹' (D j : Set M)) =
          H 0 '' (Subtype.val ⁻¹' (D j : Set M)) := by
  intro H a
  obtain ⟨β, hβ, D, _, Q, _, hd, _, _, hsum, _, hall⟩ := h.filling i hi
  refine ⟨β, hβ, D, Q, hd, hsum, ?_⟩
  intro j
  obtain ⟨hemb, hs, _, _, ⟨_, _, e, he, _⟩, him⟩ := hall j
  have hraw := (him (preimage_mono hOC) (Subset.refl _) 0).2
  have hD : D j ≤ Y := hs.trans hy.ge
  refine ⟨hemb, hD, e, ?_, hraw.symm, fun t ↦ ?_⟩
  · intro x
    exact (he x).trans (congrArg (fun z ↦ (i z).val) (h.1 (a ⟨x.val, hD x.property⟩)).symm)
  · exact (him hy.ge (hy.le.trans (preimage_mono hOC)) t).2.trans hraw.symm

assert_no_sorry included_raw_image

end LeanGeometryTests.IlmanenFilledMaterialDisks
