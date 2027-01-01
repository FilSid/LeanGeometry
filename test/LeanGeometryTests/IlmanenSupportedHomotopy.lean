module

import LeanGeometry.Ilmanen1995.SupportedHomotopy
import Mathlib.Util.AssertNoSorry

/-! # A change between two adjusted levels preserves the common band -/

namespace LeanGeometryTests.IlmanenSupportedHomotopy

open LeanGeometry.Ilmanen1995 Set
open scoped ContDiff Manifold

example {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace N] [ChartedSpace H N] {I : ModelWithCorners ℝ E H}
    {a b : Diffeomorph I I N N ∞} {S T : Set N}
    (ha : HasSupportedHomotopy a S) (hb : HasSupportedHomotopy b T) :
    ∃ F : unitInterval × N → N, Continuous F ∧ (∀ x, F (0, x) = x) ∧
      (∀ x, F (1, x) = b (a.symm x)) ∧ (∀ t, ∀ x ∉ S ∪ T, F (t, x) = x) ∧
      ∀ t, ∀ x ∈ S ∪ T, F (t, x) ∈ S ∪ T :=
  (hb.mono subset_union_right).comp (ha.symm.mono subset_union_left)

example {N : Type*} [TopologicalSpace N] :
    HasSupportedHomotopy (id : N → N) ∅ := HasSupportedHomotopy.id _

assert_no_sorry HasSupportedHomotopy
assert_no_sorry HasSupportedHomotopy.id
assert_no_sorry HasSupportedHomotopy.mono
assert_no_sorry HasSupportedHomotopy.comp
assert_no_sorry HasSupportedHomotopy.symm

end LeanGeometryTests.IlmanenSupportedHomotopy
