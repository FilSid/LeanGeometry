module

import LeanGeometry.Analysis.Calculus.SecondDerivative
import LeanGeometry.MeanCurvatureFlow.ChartArea
import Mathlib.Util.AssertNoSorry

/-! Chart changes and the normal part of the velocity in arbitrary codimension. -/
open LeanGeometry.Ilmanen1995 Filter Topology
open scoped ContDiff InnerProductSpace

variable {X Y E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

example {φ : X → Y} {F : Y → E} {x : X} (hφ : ContDiffAt ℝ 2 φ x)
    (hF : ContDiffAt ℝ 2 F (φ x)) (u v : X) :
    fderiv ℝ (fderiv ℝ (F ∘ φ)) x u v =
      fderiv ℝ F (φ x) (fderiv ℝ (fderiv ℝ φ) x u v) +
        fderiv ℝ (fderiv ℝ F) (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v) :=
  fderiv₂_chart_comp hφ hF u v

example {ι : Type*} [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E]
    (F : X → E) (e : ι → X) {N : X → E} {x : X}
    (hf : ContDiffAt ℝ 2 F x) (hn : DifferentiableAt ℝ N x)
    (h : ∀ᶠ y in 𝓝 x, ∀ j, ⟪fderiv ℝ F y (e j), N y⟫_ℝ = 0) :
    chartTangentDivergence F e N x = -⟪chartMeanCurvatureVector F e x, N x⟫_ℝ :=
  chartTangentDivergence_eq_neg_inner_mean_of_normal F e hf hn h

assert_no_sorry LeanGeometry.Ilmanen1995.fderiv₂_chart_comp
assert_no_sorry LeanGeometry.Ilmanen1995.chartTangentDivergence_eq_neg_inner_mean_of_normal
assert_no_sorry LeanGeometry.Ilmanen1995.hasDerivAt_chartArea_of_vector_mcf
assert_no_sorry LeanGeometry.Ilmanen1995.hasDerivAt_integral_chartArea_of_vector_mcf
