module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardVertical
import Mathlib.Util.AssertNoSorry

/-! A raised closed form has zero antiholomorphic derivative on vertical pairs. -/

open LeanGeometry.Kahler
open KAWA Matrix Filter
open scoped ContDiff ComplexOrder Topology Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

example (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hp : ∀ y ∈ e.val.target, let P := (metricMatrix w e y)⁻¹ * metricMatrix b e y
      P ^ 2 = P) :
    let P := fun y ↦ (metricMatrix w e y)⁻¹ * metricMatrix b e y
    DifferentiableAt ℝ P z ∧ ∀ v u : V,
      let A := wirtingerBar P z v
      A *ᵥ (P z *ᵥ u) + P z *ᵥ (A *ᵥ u) = A *ᵥ u ∧
      (P z *ᵥ v = 0 → P z *ᵥ u = 0 → A *ᵥ u = 0) :=
  hw.wirtingerBar_projection b e hz hp

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.wirtingerBar_projection
