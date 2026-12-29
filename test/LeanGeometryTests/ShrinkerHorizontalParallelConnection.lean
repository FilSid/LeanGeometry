module

import LeanGeometry.Geometry.Kahler.HorizontalParallelConnection
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Complex Filter
open scoped Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

example (hw : IsPositiveForm w)
    (e q : Chart n X) (F : E → E) (K : E → E →L[ℝ] E) {y : E}
    (hy : S y ∈ e.val.target) (hq : S (F y) ∈ q.val.target)
    (hF : DifferentiableAt ℝ F y) (hK : DifferentiableAt ℝ K y)
    (hrot : ∀ᶠ x in 𝓝 y, ∀ u,
      fderiv ℝ F x (I • u) = I • fderiv ℝ F x u ∧ K x (I • u) = I • K x u ∧
      ∀ v, fderiv ℝ K x (I • u) v = I • fderiv ℝ K x u v)
    (hmet : ∀ᶠ x in 𝓝 y, ∀ v,
      chartRealMetric w q (F x) (K x v) (K x v) = chartRealMetric w e x v v)
    (u v : E) :
    fderiv ℝ K y u v + chartRealConnection w q (F y) (fderiv ℝ F y u) (K y v) =
      K y (chartRealConnection w e y u v) :=
  hw.chartRealConnection_intertwine e q F K hy hq hF hK hrot hmet u v

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealConnection_intertwine
