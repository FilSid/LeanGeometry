module

import LeanGeometry
import Mathlib.Util.AssertNoSorry

/-! No topic imports here, so they cannot mask a missing root export. -/
open LeanGeometry.GMT LeanGeometry.MeanCurvatureFlow MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ}

example {A : Set E} {x : E} {P : OpenGA.Grassmannian E m} (h : HasUnitTangentAt A x P) :
    HasDensityAt m (μHE[m].restrict A) x 1 := h.hasDensityAt

example {U : Set E} {I : Set ℝ} {μ : ℝ → Measure E}
    (h : Brakke.IsIntegralBrakkeFlowOn m U I μ) (t : ℝ) :
    Brakke.IsIntegralBrakkeFlowOn m U I ((Iio t).indicator μ) := h.drop t

assert_no_sorry LeanGeometry.GMT.HasUnitTangentAt.hasDensityAt
assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn.drop
assert_no_sorry LeanGeometry.Ilmanen1995.fderiv₂_chart_comp
assert_no_sorry LeanGeometry.Ilmanen1995.chartMeanCurvatureVector
assert_no_sorry LeanGeometry.Ilmanen1995.isCountablySurfaceRectifiable_of_strong_tangent
assert_no_sorry LeanGeometry.Ilmanen1995.IsStationarySurfaceVarifold
