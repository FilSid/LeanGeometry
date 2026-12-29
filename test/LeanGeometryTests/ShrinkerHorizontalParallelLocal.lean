module

import LeanGeometry.Bridges.Kahler.HorizontalParallelLocal
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Set
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "T" => euclideanModelEquiv n

example
    (hw : IsPositiveForm w) (b : ↥(closedForms n X)) (e : Chart n X)
    (hbar : ∀ z ∈ e.val.target, ∀ v,
      wirtingerBar (fun z ↦ (metricMatrix w e z)⁻¹ * metricMatrix b e z) z v = 0)
    (hR : ∀ x, S x ∈ e.val.target → ∀ u v p,
      chartRealCurvature w e x u v
        (T (((metricMatrix w e (S x))⁻¹ * metricMatrix b e (S x)) *ᵥ S p)) = 0)
    {y : E} (hy : S y ∈ e.val.target) :
    let P := fun x (p : E) ↦ T (((metricMatrix w e (S x))⁻¹ * metricMatrix b e (S x)) *ᵥ S p)
    ∃ U : Set E, IsOpen U ∧ IsPreconnected U ∧ y ∈ U ∧ (∀ z ∈ U, S z ∈ e.val.target) ∧
      ∀ p, P y p = p → ∃ W : E → E, W y = p ∧ ContDiffOn ℝ ∞ W U ∧
        ∀ x ∈ U, P x (W x) = W x ∧ ∀ v, chartRealCovDeriv w e W x v = 0 :=
  hw.exists_local_parallel_of_wirtingerBar_eq_zero b e hbar hR hy

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_local_parallel_of_wirtingerBar_eq_zero
