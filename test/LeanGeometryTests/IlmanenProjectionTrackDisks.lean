module

import LeanGeometry.Ilmanen1995.ProjectionTrackDisks
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenProjectionTrackDisks

open LeanGeometry.Ilmanen1995.CollaredRegion
open Function Metric Set Topology

assert_no_sorry subset_patch_of_preconnected
assert_no_sorry image_eq_of_mapsTo_disk
assert_no_sorry homotopy_disk_image_eq

-- No injectivity hypothesis on the raw material projection.
example {Y X ι : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {f : X → Y} (hf : IsEmbedding f) {H : unitInterval × X → Y}
    (hc : Continuous H) (he : ∀ x, H (1, x) = f x)
    (e : ι → OpenPartialHomeomorph Y ℂ) (ht : ∀ i, (e i).target = ball 0 2)
    (hd : Pairwise (Disjoint on fun i ↦ (e i).source))
    (hsub : ∀ i, (e i).source ⊆ range f)
    (htracks : ∀ i x, f x ∈ (e i).source → ∀ t, H (t, x) ∈ ⋃ j, (e j).source)
    (hfix : ∀ i x, f x ∈ (e i).source → 1 < ‖e i (f x)‖ → ∀ t, H (t, x) = f x) :
    ∀ i, (fun x ↦ H (0, x)) '' (f ⁻¹' (e i).source) =
      (fun x ↦ H (1, x)) '' (f ⁻¹' (e i).source) := by
  intro i
  have hh := homotopy_disk_image_eq hf hc he (fun j ↦ (e j).source)
    (fun j ↦ (e j).open_source) hd i (e i) rfl zero_lt_two (ht i) one_lt_two
    (hsub i) (htracks i) (hfix i)
  exact (hh 0).trans (hh 1).symm

end LeanGeometryTests.IlmanenProjectionTrackDisks
