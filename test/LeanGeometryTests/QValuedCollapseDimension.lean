module

import LeanGeometry.GMT.QValued.DLSCollapseDimension
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedCollapseDimension
open LeanGeometry.QValued MeasureTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

open InnerProductSpace
variable {m n Q : ℕ} [NeZero m] [NeZero n] [NeZero Q] {Ω : Opens (Source m)}
  {f : Source m → Sym (Source n) Q}

example (hm : 2 ≤ m) (hΩ : IsPreconnected (Ω : Set (Source m)))
    (hmin : IsDirMinimizing Ω f) (hc : ContinuousOn f Ω) :
    (∃ ζ : Source m → Source n, HarmonicOnNhd ζ (Ω : Set (Source m)) ∧
      ∀ y ∈ (Ω : Set (Source m)), f y = Sym.replicate Q (ζ y)) ∨
    (IsClosed ((Subtype.val : Ω → Source m) ⁻¹' dlsFullMultiplicity Ω f) ∧
      dimH (dlsFullMultiplicity Ω f) ≤ (m:ℝ≥0∞) - 2) :=
  dls_proposition_3_22 hm hΩ hmin hc

example (hm : 2 ≤ m) {α : ℝ} (hf : IsDLSTangent f α)
    (hc : ∀ y, sheetBarycenter (f y) = 0) :
    dimH {y | f y = Sym.replicate Q 0} ≤ (m:ℝ≥0∞) - 2 :=
  hf.zero_dim_le hm hc

assert_no_sorry LeanGeometry.QValued.dls_open_cover_of_hausdorff_null
assert_no_sorry LeanGeometry.QValued.DLSLocalCover
assert_no_sorry LeanGeometry.QValued.dls_dimH_le_of_local_covers
assert_no_sorry LeanGeometry.QValued.dls_dimH_of_tangents
assert_no_sorry LeanGeometry.QValued.dls_blowup_preserves_symmetries
assert_no_sorry LeanGeometry.QValued.IsDLSTangent.zero_dim_le
assert_no_sorry LeanGeometry.QValued.IsDLSCenteredMinimizer.zero_dim_le
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_22

end LeanGeometryTests.QValuedCollapseDimension
