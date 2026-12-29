module

import LeanGeometry.Geometry.Kahler.ShrinkerRealPair
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

example (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v p q : E) :
    chartRealMetric w e y (chartRealCurvature w e y u v p) q =
      -chartRealMetric w e y (chartRealCurvature w e y u v q) p :=
  hw.chartRealCurvature_skew e hy u v p q

example (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v p q : E) :
    chartRealMetric w e y (chartRealCurvature w e y u v p) q =
      chartRealMetric w e y (chartRealCurvature w e y p q u) v :=
  hw.chartRealCurvature_pair e hy u v p q

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    let R := chartRealCurvature w e y
    LinearMap.trace ℝ E ((R.flip u).flip v).toLinearMap = chartRealMetric hw.ricci e y u v :=
  hw.chartRealCurvature_ricci e hy u v

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCurvature_skew
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCurvature_pair
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCurvature_ricci
