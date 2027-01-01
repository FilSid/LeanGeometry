module

import LeanGeometry.Ilmanen1995.ProjectedDiskImage
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenProjectedDiskImage

open LeanGeometry.Ilmanen1995
open Function Metric Set

assert_no_sorry ball_subset_image_of_fixed_circle
assert_no_sorry CollaredRegion.disk_image_eq_iff_mapsTo
assert_no_sorry CollaredRegion.projected_disk_image_dichotomy

-- A single collar circle missed by the core suffices, even when the core map folds.
example {Y : Type*} [TopologicalSpace Y] [T2Space Y] (e : OpenPartialHomeomorph Y ℂ)
    {R a b : ℝ} (ht : e.target = ball 0 R) (ha : 0 ≤ a) (hb : b ∈ Ioo a R)
    {p : ℂ → Y} (hp : ContinuousOn p (ball 0 R))
    (hfix : ∀ z ∈ ball (0 : ℂ) R, a < ‖z‖ → p z = e.symm z)
    (hsep : Disjoint (p '' closedBall 0 a) (e.symm '' sphere 0 b)) :
    p '' ball 0 R = e.source := by
  rcases CollaredRegion.projected_disk_image_dichotomy e ht ha (hb.1.trans hb.2) hp hfix
    with he | ⟨_, hcross, _⟩
  · exact he
  obtain ⟨z, hz, w, hw, he⟩ := hcross b hb
  exact (Set.disjoint_left.mp hsep (mem_image_of_mem p hz) ⟨w, hw, he.symm⟩).elim

end LeanGeometryTests.IlmanenProjectedDiskImage
