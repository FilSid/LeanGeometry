module
import Mathlib.Util.AssertNoSorry
import PaperLib.Geometry.BrakkeFlow.IntegralBrakkeFlow

open Filter MeasureTheory Set
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

example {k : ℕ} {μ : ℝ → Measure E} {X₀ : E × ℝ} {R : ℝ} (hR : 0 < R)
    (hmono : MonotoneOn (brakkeGaussianDensityRatio k μ X₀) (Ioc 0 R)) :
    Tendsto (brakkeGaussianDensityRatio k μ X₀) (𝓝[>] 0) (𝓝 (brakkeGaussianDensity k μ X₀)) :=
  tendsto_brakkeGaussianDensityRatio_of_monotoneOn hR hmono

example {k : ℕ} {I J : Set ℝ} {μ : ℝ → Measure E}
    (hμ : IsIntegralBrakkeFlowOn k I μ) (hJI : J ⊆ I) : IsIntegralBrakkeFlowOn k J μ :=
  hμ.mono hJI


assert_no_sorry MeasureTheory.IsIntegralBrakkeFlowOn.mono
#print axioms MeasureTheory.IsIntegralBrakkeFlowOn.mono
