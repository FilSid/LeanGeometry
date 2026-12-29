module

import LeanGeometry.Geometry.Kahler.HorizontalBracket
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter Matrix
open scoped Topology Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

example (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (u : E) :
    let P := (metricMatrix w e (S y))⁻¹ * metricMatrix b e (S y)
    P ^ 2 = P → (P *ᵥ S u = S u ↔
      ∀ t : E, P *ᵥ S t = 0 → chartRealMetric w e y u t = 0) :=
  hw.raised_fixed_iff_orthogonal b e hy u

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
      k (F x) (fderiv ℝ F x u) (fderiv ℝ F x v)) :
    let P := (metricMatrix w e (S y))⁻¹ * metricMatrix b e (S y)
    let D := chartRealCovDeriv w e V y (U y)
    let L := fderiv ℝ V y (U y) - fderiv ℝ U y (V y)
    P ^ 2 = P → (∀ t, P *ᵥ S t = 0 → fderiv ℝ F y t = 0) →
      P *ᵥ S (D - (1 / 2 : ℝ) • L) = S (D - (1 / 2 : ℝ) • L) :=
  hw.chartRealCovDeriv_sub_half_bracket_horizontal b e hy hu hv hU hV hk hs hf hp

assert_no_sorry IsPositiveForm.raised_fixed_iff_orthogonal
assert_no_sorry IsPositiveForm.chartRealCovDeriv_sub_half_bracket_horizontal
