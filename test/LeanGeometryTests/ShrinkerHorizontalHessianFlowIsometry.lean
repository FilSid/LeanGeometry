module

import LeanGeometry.Geometry.Kahler.HorizontalHessianFlowIsometry
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Complex
open scoped ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

example (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e q : Chart n X) {z y : V}
    (hz : z ∈ e.val.target) (hy : y ∈ q.val.target)
    (D : V →L[ℂ] V) {r : ℝ} (hr : r ≠ 0)
    (hP : let P := (metricMatrix w e z)⁻¹ * metricMatrix b e z
          P ^ 2 = P)
    (hg : ∀ u v, w.val q y ![D u, D v] = w.val e z ![u,v] + (r ^ 2 - 1) * b.val e z ![u,v])
    (hb : ∀ u v, b.val q y ![D u, D v] = r ^ 2 * b.val e z ![u,v]) :
    let J := LinearMap.toMatrix' D.toLinearMap
    let P := (metricMatrix w e z)⁻¹ * metricMatrix b e z
    let Q := (metricMatrix w q y)⁻¹ * metricMatrix b q y
    J * P = Q * J ∧
      ∃ L : V →L[ℝ] V, (∀ v, w.val q y ![L v, I • L v] = w.val e z ![v, I • v]) ∧
        ∀ v, D v = L (r • (P *ᵥ v) + (v - P *ᵥ v)) :=
  hw.exists_isometry_of_projection_pullback b e q hz hy D hr hP hg hb

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_isometry_of_projection_pullback
