module
import Transfer

open Filter LeanGeometry.GMT MeasureTheory Set Topology
open scoped ENNReal

theorem reviewFull : (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} {N M : Set E} {x : E} {P : OpenGA.Grassmannian E m},
    MeasurableSet N → MeasurableSet M → N ⊆ M →
    (∃ s ∈ 𝓝 x, ((μHE[m] : Measure E).restrict M) s < ⊤) →
    HasUnitTangentAt N x P →
    Tendsto (fun r : ℝ ↦ (μHE[m] : Measure E) ((M \ N) ∩ Metric.ball x r) /
      (ENNReal.ofReal r) ^ m) (𝓝[>] 0) (𝓝 0) →
    HasUnitTangentAt M x P) :=
  @LeanGeometry.GMT.hasUnitTangentAt_of_subset_of_tendsto_zero
#check @LeanGeometry.GMT.hasUnitTangentAt_of_subset_of_tendsto_zero
#print axioms reviewFull
#print axioms LeanGeometry.GMT.hasUnitTangentAt_of_subset_of_tendsto_zero
#print axioms LeanGeometry.GMT.eventually_norm_sub_setIntegral_le_of_subset
