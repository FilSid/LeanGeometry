module

import LeanGeometry.Geometry.Kahler.InverseMetric
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix
open scoped ContDiff Manifold ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

example (hw : IsPositiveForm w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun y ↦ (metricMatrix w e y)⁻¹ i j) z := by
  exact hw.contDiffAt_inverse_metric_entry e hz i j

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.contDiffAt_inverse_metric_entry

example (hw : IsPositiveForm w) (e : Chart n X) :
    let A := fun y ↦ (metricMatrix w e ((euclideanModelEquiv n).symm y))⁻¹
    let U := potentialDomain e ⊤
    (∀ i j, ContDiffOn ℝ ∞ (fun y ↦ A y i j) U) ∧ ∀ y ∈ U, (A y).PosDef := by
  exact hw.contDiffOn_inverse_metric e

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.contDiffOn_inverse_metric
