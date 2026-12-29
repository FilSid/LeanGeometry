module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardFixed
import Mathlib.Util.AssertNoSorry

/-! One rotating dilation at a fixed point kills all components of the derivative. -/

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
    {F : V → V} (hF : ContDiffAt ℂ 2 F z) (hfix : F z = z)
    (he : ∀ᶠ x in 𝓝 z, let J := LinearMap.toMatrix' (fderiv ℂ F x).toLinearMap
      let P := fun y ↦ (metricMatrix w e y)⁻¹ * metricMatrix b e y
      J * P x = P (F x) * J)
    {c : ℂ} (hc : c ≠ star c) (hn : c * star c ≠ 1)
    (hD : ∀ v : V, let P := (metricMatrix w e z)⁻¹ * metricMatrix b e z
      fderiv ℂ F z v = c • (P *ᵥ v) + (v - P *ᵥ v)) :
    ∀ v, wirtingerBar (fun y ↦ (metricMatrix w e y)⁻¹ * metricMatrix b e y) z v = 0 :=
  hw.wirtingerBar_projection_eq_zero_of_fixed b e hz hp hF hfix he hc hn hD

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.wirtingerBar_projection_eq_zero_of_fixed
