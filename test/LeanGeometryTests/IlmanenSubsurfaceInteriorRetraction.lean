module

import LeanGeometry.Ilmanen1995.SubsurfaceInteriorRetraction
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenSubsurfaceInteriorRetraction

open LeanGeometry.Ilmanen1995 Set
open scoped ContDiff

assert_no_sorry CompactSmoothSubsurface.exists_compact_retract_interior
assert_no_sorry exists_homotopy_retract_boundary_compl

-- A single self-map works for all components, even if the surface is empty.
example {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (ℝ × ℝ) X]
    {n : ℕ∞ω} (S : CompactSmoothSubsurface X n) (hn : n ≠ 0) :
    ∃ f : C(S.carrier, S.carrier), Disjoint (range f) S.boundary ∧
      f.Homotopic (ContinuousMap.id S.carrier) := by
  obtain ⟨K, g, _, hK, _, _, f, hf, h⟩ := S.exists_compact_retract_interior hn
  refine ⟨f, disjoint_left.mpr ?_, h⟩
  rintro _ ⟨x, rfl⟩ hx
  exact (hK (g x).property).2 ⟨f x, hx, hf x⟩

end LeanGeometryTests.IlmanenSubsurfaceInteriorRetraction
