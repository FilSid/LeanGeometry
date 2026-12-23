module
import Transfer

open Filter LeanGeometry.GMT MeasureTheory Set Topology
open scoped ENNReal

#check @LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff
theorem independentTarget : (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} {N M : Set E} {x : E} {P : OpenGA.Grassmannian E m},
    MeasurableSet N → MeasurableSet M → N ⊆ M →
    (∃ s ∈ 𝓝 x, ((μHE[m] : Measure E).restrict M) s < ⊤) →
    HasUnitTangentAt N x P →
    Tendsto (fun r : ℝ ↦ (μHE[m] : Measure E) ((M \ N) ∩ Metric.ball x r) /
      (ENNReal.ofReal r) ^ m) (𝓝[>] 0) (𝓝 0) →
    HasUnitTangentAt M x P) :=
  @LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff
#print axioms independentTarget
#print axioms LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff
