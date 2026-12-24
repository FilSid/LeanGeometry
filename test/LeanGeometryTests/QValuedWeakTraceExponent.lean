module

import LeanGeometry.GMT.QValued.DLSWeakTraceExponent
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedWeakTraceExponent
open LeanGeometry.QValued MeasureTheory TopologicalSpace Bornology Set
open scoped ENNReal
attribute [local instance] matchingMetric

variable {n m Q : ℕ} {p q : ℝ≥0∞} {Ω : Opens (Source (m+1))}
local notation "X" => Source (m+1)
variable {u : ℕ → X → Sym (Source n) Q} {f a : X → Sym (Source n) Q}

example :
    DLSWeakConvergence Ω p u f → IsDLSLipschitzDomain Ω → IsBounded (Ω : Set X) →
      1 < p → 1 ≤ q → q ≤ p → (∀ k, HasSobolevTraceAt Ω q (u k) a) →
      MemMetricSobolev Ω q f ∧ HasSobolevTraceAt Ω q f a :=
  DLSWeakConvergence.fixed_trace_of_le

example :
    DLSWeakConvergence Ω p u f → IsDLSLipschitzDomain Ω → IsBounded (Ω : Set X) →
      2 ≤ p → (∀ k, HasSobolevTrace Ω (u k) a) →
      MemMetricSobolev Ω 2 f ∧ HasSobolevTrace Ω f a :=
  dls_proposition_2_10_mixed

assert_no_sorry LeanGeometry.QValued.MemMetricSobolev.mono_exponent
assert_no_sorry LeanGeometry.QValued.DLSWeakConvergence.fixed_trace_of_le
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_10_mixed

end LeanGeometryTests.QValuedWeakTraceExponent
