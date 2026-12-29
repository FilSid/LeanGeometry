module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardLimit
import Mathlib.Util.AssertNoSorry

/-! The normalized differential transports vanishing from the limiting chart. -/

open LeanGeometry.Kahler
open KAWA Matrix Filter
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

example (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hp : ∀ y ∈ e.val.target, let P := (metricMatrix w e y)⁻¹ * metricMatrix b e y
      P ^ 2 = P)
    {Q : V → M} {y : V} (hc : ContDiffAt ℝ 1 Q y) (hzero : ∀ v, wirtingerBar Q y v = 0)
    {F : ℕ → V → V} (hF : ∀ j, ContDiffAt ℂ 2 (F j) z)
    (hy : Tendsto (fun j ↦ F j z) atTop (𝓝 y))
    (he : ∀ j, ∀ᶠ x in 𝓝 z, let D := LinearMap.toMatrix' (fderiv ℂ (F j) x).toLinearMap
      let P := (metricMatrix w e x)⁻¹ * metricMatrix b e x
      D * P = Q (F j x) * D)
    {J : ℕ → V →L[ℝ] V} {K : V →L[ℝ] V}
    (hK : Function.Injective K) (hk : ∀ u, Tendsto (fun j ↦ J j u) atTop (𝓝 (K u)))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ j, r j ≠ 0)
    (hD : ∀ j (v : V), let P := (metricMatrix w e z)⁻¹ * metricMatrix b e z
      fderiv ℂ (F j) z v = J j (r j • (P *ᵥ v) + (v - P *ᵥ v))) :
    ∀ v, wirtingerBar (fun x ↦ (metricMatrix w e x)⁻¹ * metricMatrix b e x) z v = 0 :=
  hw.wirtingerBar_projection_eq_zero_of_tendsto b e hz hp hc hzero hF hy he hK hk hr hn hD

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.wirtingerBar_projection_eq_zero_of_tendsto
