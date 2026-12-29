module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardCurvatureLimit
import Mathlib.Util.AssertNoSorry

/-! A contracting intertwining sequence forces vanishing on the image bundle. -/

open LeanGeometry.Kahler
open KAWA Matrix Filter
open scoped Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

example (hw : IsPositiveForm w)
    (e q : Chart n X) {z y : V} (hz : z ∈ e.val.target) (hy : y ∈ q.val.target)
    {x : ℕ → V} (hx : Tendsto x atTop (𝓝 y)) (P : M) (hi : P ^ 2 = P)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (J : ℕ → V →L[ℝ] V) (D : ℕ → V →L[ℂ] V)
    (hJ : ∀ j v, w.val q (x j) ![J j v, Complex.I • J j v] =
      w.val e z ![v, Complex.I • v])
    (hD : ∀ j v, D j v = J j (r j • (P *ᵥ v) + (v - P *ᵥ v)))
    (hc : ∀ j u v p, T (J j (S (chartRealCurvature w e (T z) (T u) (T v) (T p)))) =
      chartRealCurvature w q (T (x j)) (T (D j u)) (T (D j v)) (T (J j p)))
    (u v p : E) :
    chartRealCurvature w e (T z) u v (T (P *ᵥ S p)) = 0 :=
  hw.chartRealCurvature_eq_zero_of_contraction e q hz hy hx P hi hr J D hJ hD hc u v p

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCurvature_eq_zero_of_contraction
