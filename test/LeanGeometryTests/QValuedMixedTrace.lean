module

import LeanGeometry.GMT.QValued.DLSMixedTrace
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedMixedTrace
open LeanGeometry.QValued MeasureTheory TopologicalSpace Bornology Set
open scoped ENNReal
attribute [local instance] matchingMetric
local notation "X" => Source 1
local notation "Y" => Sym ℝ 1

assert_no_sorry LeanGeometry.QValued.dls_mixed_trace_counterexample

/-- The exponent-two fixed-trace class can lose a limit even with an
exponent strictly above one and preservation of its boundary values. -/
example :
    ∃ (p : ℝ≥0∞) (V : Opens X) (u : ℕ → X → Y) (f a : X → Y),
      1 < p ∧ p < 2 ∧ IsBounded (V : Set X) ∧ IsConnected (V : Set X) ∧
      IsDLSLipschitzDomain (n := 0) V ∧ DLSWeakConvergence V p u f ∧
      (∀ k, MemMetricSobolev V 2 (u k) ∧ HasSobolevTrace V (u k) a) ∧
      HasSobolevTraceAt V p f a ∧ ¬ MemMetricSobolev V 2 f := by
  obtain ⟨V,u,f,hb,hc,hV,hp,hp',hw,hu,_,ht,hf⟩ := dls_mixed_trace_counterexample
  exact ⟨_,V,u,f,_,hp,hp',hb,hc,hV,hw,fun k => ⟨(hu k).2.1,(hu k).2.2.1⟩,ht,hf⟩

end LeanGeometryTests.QValuedMixedTrace
