module

import LeanGeometry.Geometry.Kahler.SubmersionVertical
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter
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
    (t : E) (ht : ∀ p, chartRealMetric b e y t p = 0)
    (hk : chartKoszul b e y (U y) (V y) t = 0) :
    chartRealMetric w e y (chartRealCovDeriv w e V y (U y)) t =
      1 / 2 * chartRealMetric w e y (fderiv ℝ V y (U y) - fderiv ℝ U y (V y)) t :=
  hw.chartRealCovDeriv_vertical_of_koszul b e hy hu hv hU hV t ht hk

example (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    {U V : E → E} (hu : DifferentiableAt ℝ U y) (hv : DifferentiableAt ℝ V y)
    (hU : ∀ᶠ x in 𝓝 y, ∀ t, chartRealMetric (w - b) e x (U x) t = 0)
    (hV : ∀ᶠ x in 𝓝 y, ∀ t, chartRealMetric (w - b) e x (V x) t = 0)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : E → B} {k : B → B →L[ℝ] B →L[ℝ] ℝ}
    (hk : DifferentiableAt ℝ k (F y)) (hs : ∀ u v, k (F y) u v = k (F y) v u)
    (hf : ContDiffAt ℝ 2 F y)
    (hp : ∀ᶠ x in 𝓝 y, ∀ u v, chartRealMetric b e x u v =
      k (F x) (fderiv ℝ F x u) (fderiv ℝ F x v))
    (t : E) (ht : fderiv ℝ F y t = 0) :
    chartRealMetric w e y (chartRealCovDeriv w e V y (U y)) t =
      1 / 2 * chartRealMetric w e y (fderiv ℝ V y (U y) - fderiv ℝ U y (V y)) t :=
  hw.chartRealCovDeriv_vertical_of_pullback b e hy hu hv hU hV hk hs hf hp t ht

assert_no_sorry IsPositiveForm.chartRealCovDeriv_vertical_of_koszul
assert_no_sorry IsPositiveForm.chartRealCovDeriv_vertical_of_pullback
