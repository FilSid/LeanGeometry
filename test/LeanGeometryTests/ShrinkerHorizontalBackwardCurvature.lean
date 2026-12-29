module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardCurvature
import Mathlib.Util.AssertNoSorry

/-! Curvature transport over a holomorphic map in complex coordinates. -/

open LeanGeometry.Kahler
open KAWA Matrix Complex Filter
open scoped Topology Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

example (hw : IsPositiveForm w)
    (e q : Chart n X) {F : V → V} {A : V → M} {z : V} (hz : z ∈ e.val.target)
    (hq : F z ∈ q.val.target)
    (h : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ A x ∧ DifferentiableAt ℂ F x ∧
      ∀ v, w.val q (F x) ![A x *ᵥ v, I • (A x *ᵥ v)] = w.val e x ![v, I • v])
    (u v p : V) :
    T (A z *ᵥ S (chartRealCurvature w e (T z) (T u) (T v) (T p))) =
      chartRealCurvature w q (T (F z)) (T (fderiv ℂ F z u)) (T (fderiv ℂ F z v)) (T (A z *ᵥ p)) :=
  hw.chartRealCurvature_intertwine_of_holomorphic e q hz hq h u v p

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCurvature_intertwine_of_holomorphic
