module

import LeanGeometry.Geometry.Kahler.HorizontalParallelChange
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Complex Filter
open scoped Manifold ContDiff Topology ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "T" => euclideanModelEquiv n

example (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e q : Chart n X) {x : X}
    (he : x ∈ e.val.source) (hq : x ∈ q.val.source) (v : E) :
    let P := fun (r : Chart n X) (v : E) ↦
      T (((metricMatrix w r (r.val x))⁻¹ * metricMatrix b r (r.val x)) *ᵥ S v)
    P q (chartRealTransition e q x v) = chartRealTransition e q x (P e v) :=
  hw.chartRealTransition_raised b e q he hq v

example (hw : IsPositiveForm w)
    (e q : Chart n X) {x : X} (he : x ∈ e.val.source) (hq : x ∈ q.val.source)
    {W : E → E} (hW : ContDiffAt ℝ ∞ W (T (e.val x)))
    (hpar : ∀ v, chartRealCovDeriv w e W (T (e.val x)) v = 0) :
    let F := (T) ∘ (q.val ∘ e.val.symm) ∘ S
    let G := (T) ∘ (e.val ∘ q.val.symm) ∘ S
    let Wq := fun z ↦ fderiv ℝ F (G z) (W (G z))
    ContDiffAt ℝ ∞ Wq (T (q.val x)) ∧
      ∀ v, chartRealCovDeriv w q Wq (T (q.val x)) v = 0 :=
  hw.chartRealCovDeriv_transition e q he hq hW hpar

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealTransition_raised
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_transition
