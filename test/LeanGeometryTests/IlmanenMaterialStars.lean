module

import LeanGeometry.Ilmanen1995.MaterialStars
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenMaterialStars

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.ControlledSheetProjection

open Filter Metric Set TopologicalSpace

assert_no_sorry exists_projectionStarCover
assert_no_sorry exists_materialStars

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold} (q : ControlledSheetProjection A K)

/-- Use the same cover on a sequence of varying domains. The continuous slide
on each subtype has the prescribed start on each restricted patch. A single
late threshold handles all frequently intersecting pairs simultaneously. -/
theorem materialStars_slide_client (hK : IsCompact K) :
    ∃ C : A.ProjectionStarCover K, ∀ (V : ℕ → Opens A.manifold) (F : ℕ → A.manifold → E),
      (∀ᶠ k in atTop, (V k : Set A.manifold) ⊆ K ∧ ContinuousOn (F k) (V k) ∧
        ∀ y ∈ V k, dist (F k y) (A.immersion y) < q.radius) →
      let D := fun k i ↦ C.patch i ∩ (V k : Set A.manifold)
      ∀ᶠ k in atTop,
        let H := fun u : unitInterval × V k ↦ q.slide u.1 u.2.val (F k u.2.val)
        Continuous H ∧ (∀ y, H (1, y) = y.val) ∧
        (∀ y : V k, ∃ i ∈ C.centers, y.val ∈ D k i ∧ H (0, y) = C.formula i (F k y.val)) ∧
        ∀ i j, (∃ᶠ n in atTop, (D n i ∩ D n j).Nonempty) →
          EqOn (C.formula i) (C.formula j) (F k '' (D k i ∪ D k j)) := by
  obtain ⟨C, _, hr, hC⟩ := q.exists_materialStars hK
  refine ⟨C, ?_⟩
  intro V F h D
  filter_upwards [h] with k hk
  intro H
  obtain ⟨hV, hF, hd⟩ := hk
  obtain ⟨hc, he, _⟩ := hC (V k) (F k) hV hd
  have hs := q.slide_spec (fun y : V k ↦ y.val) (fun y ↦ F k y.val)
    continuous_subtype_val hF.domRestrict (fun y ↦ hV y.property) (fun y ↦ hd _ y.property)
  refine ⟨hs.1, hs.2.1, ?_, ?_⟩
  · intro y
    obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp (hc y.property)
    exact ⟨i, hi, hy, he i hy⟩
  · intro i j hij
    obtain ⟨n, x, hxi, hxj⟩ := hij.exists
    refine (C.eqOn_thickening_of_overlap (i := i) (j := j)
      ⟨x, subset_closure hxi.1, subset_closure hxj.1⟩).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    refine mem_thickening_iff.mpr ⟨A.immersion y, mem_image_of_mem _ ?_, ?_⟩
    · exact hy.imp (fun h ↦ subset_closure h.1) (fun h ↦ subset_closure h.1)
    · rw [hr]
      exact hd y (hy.elim And.right And.right)

assert_no_sorry materialStars_slide_client

end LeanGeometryTests.IlmanenMaterialStars
