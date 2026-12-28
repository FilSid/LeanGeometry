module

import LeanGeometry.Geometry.Kahler.PrimitiveOrder
import Mathlib.Util.AssertNoSorry

/-! # Finite-time matrix bounds for the flow -/

open LeanGeometry.Kahler
open Filter KAWA Matrix Complex
open scoped Topology Manifold ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

example (hw : IsPositiveForm w) (Φ : Flow ℝ X)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
      DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (a : ℝ) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (t : ℝ) :
    (rescaledMetricMatrix w Φ a e z t).PosDef :=
  IsPositiveForm.posDef_rescaledMetricMatrix hw Φ hd a e hz t

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.posDef_rescaledMetricMatrix

example (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (a : ℝ) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hm : ∀ v : V, Antitone (fun t ↦ Real.exp (-2 * a * t) *
      pullbackPairing w (Φ t) e z v (I • v))) {t : ℝ} (ht : 0 ≤ t) :
    (metricMatrix w e z - rescaledMetricMatrix w Φ a e z t).PosSemidef :=
  posSemidef_metricMatrix_sub_rescaled w Φ a e hz hm ht

assert_no_sorry LeanGeometry.Kahler.posSemidef_metricMatrix_sub_rescaled
