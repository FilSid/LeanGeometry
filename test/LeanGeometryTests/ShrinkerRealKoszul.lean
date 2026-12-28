module

import LeanGeometry.Geometry.Kahler.ShrinkerRealKoszul
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

example (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (ha : DifferentiableAt ℂ (hw.chartGradient f e) (S y))
    (u v : E) :
    fderiv ℝ (fderiv ℝ (f ∘ e.val.symm ∘ S)) y u v -
      1 / 2 * chartKoszul w e y u v (T (hw.chartGradient f e (S y))) =
      chartRealMetric (ddC n X f) e y u v :=
  hw.hessian_sub_koszul f e hy ha u v

assert_no_sorry LeanGeometry.Kahler.chartRealMetric
assert_no_sorry LeanGeometry.Kahler.chartRealMetric_symm
assert_no_sorry LeanGeometry.Kahler.chartRealMetric_smooth
assert_no_sorry LeanGeometry.Kahler.fderiv_chartRealMetric
assert_no_sorry LeanGeometry.Kahler.chartKoszul
assert_no_sorry LeanGeometry.Kahler.chartKoszul_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hessian_sub_koszul
