module

import LeanGeometry.GMT.QValued.SingularSet
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedSingular
open LeanGeometry.QValued MeasureTheory Filter Metric Set Topology TopologicalSpace Bornology
open scoped ENNReal NNReal RealInnerProductSpace
attribute [local instance] matchingMetric
variable {m n Q : ℕ} {Ω : Opens (Source m)} {f : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))


variable {x y : Source m} {r R α : ℝ}


example [NeZero m] [NeZero n] [NeZero Q] (hm : 2 ≤ m)
    (h : IsDirMinimizing Ω f) : dimH (dlsSingularSet Ω f) ≤ (m:ℝ≥0∞) - 2 :=
  (dls_theorem_0_11 hm h).2.2

example [NeZero n] [NeZero Q] {U : Opens (Source 2)} {u : Source 2 → Sym (Source n) Q}
    (h : IsDirMinimizing U u) : (dlsSingularSet U u).Countable :=
  (dls_theorem_0_11_planar h).2

example [NeZero n] [NeZero Q] {U : Opens (Source 3)} {u : Source 3 → Sym (Source n) Q}
    (h : IsDirMinimizing U u) : dimH (dlsSingularSet U u) ≤ 1 := by
  refine (dls_theorem_0_11 (by decide) h).2.2.trans ?_
  rw [tsub_le_iff_right]
  norm_num

example {u : Source m → ℝ} (h : InnerProductSpace.HarmonicAt u x) :
    AnalyticAt ℝ u x := dls_harmonic_analyticAt h

example {u : Source m → Source n} (h : InnerProductSpace.HarmonicOnNhd u (Ω : Set (Source m))) :
    AnalyticOnNhd ℝ u (Ω : Set (Source m)) := dls_harmonic_analytic h

assert_no_sorry LeanGeometry.QValued.dls_theorem_0_11_planar
assert_no_sorry LeanGeometry.QValued.dls_theorem_0_11
assert_no_sorry LeanGeometry.QValued.dls_continuous_labels
assert_no_sorry LeanGeometry.QValued.IsDLSRegularAt.labels
assert_no_sorry LeanGeometry.QValued.IsDLSRegularAt.mono
assert_no_sorry LeanGeometry.QValued.IsDLSRegularAt.join
assert_no_sorry LeanGeometry.QValued.dls_singularSet_join_subset
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.local_split
assert_no_sorry LeanGeometry.QValued.dls_harmonic_analytic
assert_no_sorry LeanGeometry.QValued.dls_singularSet_replicate_eq_empty
assert_no_sorry LeanGeometry.QValued.dls_harmonic_smooth
assert_no_sorry LeanGeometry.QValued.dls_harmonic_directional
assert_no_sorry LeanGeometry.QValued.dls_harmonic_iterated_bound
assert_no_sorry LeanGeometry.QValued.dls_harmonic_factorial_bound
assert_no_sorry LeanGeometry.QValued.dls_harmonic_analyticAt

end LeanGeometryTests.QValuedSingular
