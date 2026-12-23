module
import Mathlib.Util.AssertNoSorry
import PaperLib.Geometry.GeometricFlow.MeanCurvatureFlows

open Filter Manifold MeasureTheory Module Set
open scoped ContDiff InnerProductSpace Manifold Topology
section SmoothFlow

open PaperLib.CurvatureFlows

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (finrank ℝ E = n + 1)]

example (hn : 1 ≤ n) (R : ℝ) :
    IsSmoothMeanCurvatureFlowOn (𝓡 n) 𝓘(ℝ, E)
      (fun (t : ℝ) (p : Metric.sphere (0 : E) 1) ↦ Real.sqrt (R ^ 2 - 2 * (n : ℝ) * t) • (p : E))
      (Iio (R ^ 2 / (2 * (n : ℝ)))) :=
  isSmoothMeanCurvatureFlowOn_shrinkingSphere hn R

end SmoothFlow

assert_no_sorry PaperLib.CurvatureFlows.isSmoothMeanCurvatureFlowOn_shrinkingSphere
#print axioms PaperLib.CurvatureFlows.isSmoothMeanCurvatureFlowOn_shrinkingSphere
