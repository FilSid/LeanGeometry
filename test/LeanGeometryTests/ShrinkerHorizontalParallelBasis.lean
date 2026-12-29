module

import LeanGeometry.Geometry.Kahler.HorizontalParallelBasis
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Complex Matrix
open scoped ComplexOrder

variable {n d : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "T" => euclideanModelEquiv n
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}

example (hw : IsPositiveForm w)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (P : M)
    (hp : P ^ 2 = P) (ht : P.trace = (d : ℂ)) :
    ∃ U : Fin d → E, (∀ i, P *ᵥ S (U i) = S (U i)) ∧
      (∀ i j, chartRealMetric w e (T z) (U i) (U j) = if i = j then 1 else 0) ∧
      ∀ i j, chartRealMetric w e (T z) (U i) (I • U j) = 0 :=
  hw.exists_orthonormal_of_projection e hz P hp ht

example (hw : IsPositiveForm w)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (P : M)
    (hp : P ^ 2 = P) (ht : P.trace = (d : ℂ)) (U : Fin d → E)
    (hi : ∀ i, P *ᵥ S (U i) = S (U i))
    (hu : ∀ i j, chartRealMetric w e (T z) (U i) (U j) = if i = j then 1 else 0)
    (hj : ∀ i j, chartRealMetric w e (T z) (U i) (I • U j) = 0)
    (v : E) (hv : P *ᵥ S v = S v) :
    v = ∑ i, (chartRealMetric w e (T z) v (U i) • U i +
      chartRealMetric w e (T z) v (I • U i) • (I • U i)) :=
  hw.eq_sum_of_orthonormal_projection e hz P hp ht U hi hu hj v hv

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_orthonormal_of_projection
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.eq_sum_of_orthonormal_projection
