module

import LeanGeometry.Geometry.Kahler.DriftBochnerDivergence
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "EndR" => (E →L[ℝ] E)

noncomputable example (w : ↥(closedForms n X)) (e : Chart n X)
    (W : E → E) (y : E) : EndR :=
  chartRealCovDeriv w e W y

example (w : ↥(closedForms n X)) (e : Chart n X)
    (W : E → E) (y p : E) :
    chartRealCovDeriv w e W y p = fderiv ℝ W y p + chartRealConnection w e y (W y) p :=
  chartRealCovDeriv_apply w e W y p

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example (hw : IsPositiveForm w)
    (e : Chart n X) {W : E → E} {y : E} (hy : S y ∈ e.val.target) (hW : ContDiffAt ℝ 2 W y) :
    let H := chartRealCovDeriv w e W
    LinearMap.trace ℝ E (chartRealCovDeriv w e (fun z ↦ H z (W z)) y).toLinearMap =
      LinearMap.trace ℝ E ((H y).toLinearMap * (H y).toLinearMap) +
        chartRealMetric hw.ricci e y (W y) (W y) +
        fderiv ℝ (fun z ↦ LinearMap.trace ℝ E (H z).toLinearMap) y (W y) :=
  hw.chartRealCovDeriv_trace_acceleration e hy hW

assert_no_sorry LeanGeometry.Kahler.chartRealCovDeriv
assert_no_sorry LeanGeometry.Kahler.chartRealCovDeriv_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_trace_acceleration
