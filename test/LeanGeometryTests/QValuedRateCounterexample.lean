module

import LeanGeometry.GMT.QValued.DLSRateCounterexample
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedRateCounterexample
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
open Filter
open scoped Topology
example :
    ∃ f : Source 2 → Sym (Source 2) 1, Continuous f ∧ IsDirMinimizing (dlsUnitBall (Source 2)) f ∧
      f 0 ≠ Sym.replicate 1 0 ∧ 0 < dlsBallEnergy f 0 1 ∧
      Tendsto (dlsFrequency f 0) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ D₀ : ℝ, 0 < D₀ → ¬ ∀ᶠ r in 𝓝[>] (0:ℝ),
        0 ≤ dlsBallEnergy f 0 r / r ^ (2 * (0:ℝ)) - D₀ :=
  dls_proposition_5_2_counterexample

end

assert_no_sorry LeanGeometry.QValued.dls_proposition_5_2_counterexample

end LeanGeometryTests.QValuedRateCounterexample
