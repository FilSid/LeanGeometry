module

import LeanGeometry.Geometry.Kahler.ShrinkerRealCurvature
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Complex
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "EndR" => (E →L[ℝ] E)

noncomputable example (w : ↥(closedForms n X)) (e : Chart n X) (y : E) :
    E →L[ℝ] E →L[ℝ] EndR :=
  chartRealCurvature w e y

example (w : ↥(closedForms n X)) (e : Chart n X) (y u v p : E) :
    let A := chartRealConnection w e y
    let D := fderiv ℝ (chartRealConnection w e) y
    chartRealCurvature w e y u v p =
      D u v p + A u (A v p) - (D v u p + A v (A u p)) :=
  chartRealCurvature_apply w e y u v p

example (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v p : E) :
    chartRealCurvature w e y u v (I • p) = I • chartRealCurvature w e y u v p :=
  hw.chartRealCurvature_rotate e hy u v p

example (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v p : E) :
    chartRealCurvature w e y u v p =
      chartRealCurvature w e y p v u - chartRealCurvature w e y p u v :=
  hw.chartRealCurvature_bianchi e hy u v p

example (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    LinearMap.trace ℝ E (chartRealCurvature w e y u v).toLinearMap = 0 :=
  hw.chartRealCurvature_trace_zero e hy u v

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    LinearMap.trace ℝ E (I • chartRealCurvature w e y u v).toLinearMap =
      2 * hw.ricci.val e (S y) ![S u,S v] :=
  hw.chartRealCurvature_trace e hy u v

example (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target)
    (hpair : ∀ a b p q : E,
      chartRealMetric w e y (chartRealCurvature w e y a b p) q =
        chartRealMetric w e y (chartRealCurvature w e y p q a) b)
    (u v : E) :
    let R := chartRealCurvature w e y
    LinearMap.trace ℝ E ((R.flip v).flip u).toLinearMap +
        LinearMap.trace ℝ E ((R.flip u).flip v).toLinearMap =
      2 * chartRealMetric hw.ricci e y u v :=
  hw.chartRealCurvature_contraction e hy hpair u v

assert_no_sorry LeanGeometry.Kahler.chartRealCurvature_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCurvature_rotate
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCurvature_bianchi
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCurvature_trace
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCurvature_contraction
assert_no_sorry LeanGeometry.Kahler.chartRealCurvature
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCurvature_trace_zero
