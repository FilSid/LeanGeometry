module

import LeanGeometry.GMT.QValued.DLSRegularSupport
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedRegularSupport
open LeanGeometry.QValued TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {U : Set (Source m)}
  {f : Source m → Sym (Source n) Q} {x : Source m}
local notation "X" => Source m
local notation "Y" => Source n
local notation "Z" => Sym Y Q
variable [NeZero m] [NeZero Q]

example (hmin : IsDirMinimizing Ω f) (hc : ContinuousOn f Ω) (hx : x ∈ (Ω : Set X)) :
    IsDLSRegularAt Ω f x ↔ ∀ᶠ y in 𝓝 x, dlsSupportCard (f y) = dlsSupportCard (f x) :=
  hmin.regular_iff_support_locally_constant hc hx

example (hmin : IsDirMinimizing Ω f) (hc : ContinuousOn f Ω) :
    dlsSingularSet Ω f = {x | x ∈ (Ω : Set X) ∧
      ¬ ContinuousAt (fun y => dlsSupportCard (f y)) x} :=
  dls_formula_3_61 hmin hc

assert_no_sorry LeanGeometry.QValued.dlsSupportCard_eq_of_labels
assert_no_sorry LeanGeometry.QValued.dlsSupportCard_centered
assert_no_sorry LeanGeometry.QValued.IsDLSRegularAt.support_locally_constant
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.regular_of_support_locally_constant
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.regular_iff_support_locally_constant
assert_no_sorry LeanGeometry.QValued.dls_formula_3_61

end LeanGeometryTests.QValuedRegularSupport
