module

import LeanGeometry.Geometry.Kahler.HorizontalLeaves
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter Matrix Set
open scoped Topology Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

example (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    {U V : E → E} (hu : DifferentiableAt ℝ U y) (hv : DifferentiableAt ℝ V y)
    (hU : ∀ᶠ x in 𝓝 y, ∀ t, chartRealMetric (w - b) e x (U x) t = 0)
    (hV : ∀ᶠ x in 𝓝 y, ∀ t, chartRealMetric (w - b) e x (V x) t = 0)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : E → B} {k : B → B →L[ℝ] B →L[ℝ] ℝ}
    (hk : DifferentiableAt ℝ k (F y)) (hs : ∀ u v, k (F y) u v = k (F y) v u)
    (hpos : ∀ t, k (F y) t t = 0 → t = 0)
    (hf : ContDiffAt ℝ 2 F y)
    (hp : ∀ᶠ x in 𝓝 y, ∀ u v, chartRealMetric b e x u v =
      k (F x) (fderiv ℝ F x u) (fderiv ℝ F x v))
    (hP : let P := (metricMatrix w e (S y))⁻¹ * metricMatrix b e (S y)
          P ^ 2 = P) :
    ∀ t, chartRealMetric (w - b) e y (chartRealCovDeriv w e V y (U y)) t = 0 :=
  hw.chartRealCovDeriv_horizontal_of_pullback b e hy hu hv hU hV hk hs hpos hf hp hP

example (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    {U V : E → E} (hu : ContinuousAt U y) (hv : ContDiffAt ℝ 1 V y)
    {A : Set E} (ha : y ∈ closure A)
    (h : ∀ x ∈ A, ∀ t, chartRealMetric b e x (chartRealCovDeriv w e V x (U x)) t = 0) :
    ∀ t, chartRealMetric b e y (chartRealCovDeriv w e V y (U y)) t = 0 :=
  hw.chartRealCovDeriv_kernel_of_mem_closure b e hy hu hv ha h

assert_no_sorry IsPositiveForm.chartRealCovDeriv_horizontal_of_pullback
assert_no_sorry IsPositiveForm.chartRealCovDeriv_kernel_of_mem_closure
