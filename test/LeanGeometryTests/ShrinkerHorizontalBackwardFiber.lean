module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardFiber
import Mathlib.Util.AssertNoSorry

/-! A pairing-preserving map between equal-rank projection ranges is a linear equivalence. -/

open LeanGeometry.Kahler
open KAWA Matrix

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

example (hw : IsPositiveForm w)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) {u : E}
    (hu : chartRealMetric w e y u u = 0) : u = 0 :=
  hw.eq_zero_of_chartRealMetric_self_eq_zero e hy hu

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.eq_zero_of_chartRealMetric_self_eq_zero

example (hw : IsPositiveForm w)
    (e q : Chart n X) {x y : E} (hx : S x ∈ e.val.target) (hy : S y ∈ q.val.target)
    (P Q : M) (hp : P ^ 2 = P) (hq : Q ^ 2 = Q) (ht : P.trace = Q.trace)
    (L : LinearMap.range P.mulVecLin → E) (hL : ∀ v, Q *ᵥ S (L v) = S (L v))
    (hm : ∀ v u, chartRealMetric w q y (L v) (L u) =
      chartRealMetric w e x (T v.val) (T u.val)) :
    ∃ A : LinearMap.range P.mulVecLin ≃ₗ[ℝ] LinearMap.range Q.mulVecLin,
      ∀ v, T (A v).val = L v :=
  hw.exists_equiv_of_projection_pairing e q hx hy P Q hp hq ht L hL hm

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_equiv_of_projection_pairing
