module

import Continued
import Mathlib.Util.AssertNoSorry

open Filter LeanGeometry.GMT MeasureTheory Set Topology
open scoped ENNReal

-- The proposition is copied verbatim from the input to #check in Target.lean.
example : (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} {N M : Set E} {x : E} {P : OpenGA.Grassmannian E m},
    MeasurableSet N → MeasurableSet M → N ⊆ M →
    (∃ s ∈ 𝓝 x, ((μHE[m] : Measure E).restrict M) s < ⊤) →
    HasUnitTangentAt N x P →
    Tendsto (fun r : ℝ ↦ (μHE[m] : Measure E) ((M \ N) ∩ Metric.ball x r) /
      (ENNReal.ofReal r) ^ m) (𝓝[>] 0) (𝓝 0) →
    HasUnitTangentAt M x P) :=
  @HasUnitTangentAt.of_subset_of_tendsto_sdiff

assert_no_sorry LeanGeometry.GMT.eventually_norm_sub_rescaled_integral_le
assert_no_sorry LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff
#print axioms LeanGeometry.GMT.eventually_norm_sub_rescaled_integral_le
#print axioms LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff
