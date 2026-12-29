module

import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeChange
import Mathlib.Util.AssertNoSorry

/-! # Weighted Euclidean change of variables -/

open LeanGeometry.Kahler Set MeasureTheory
open scoped ENNReal Topology
local notation "E(" n ")" => EuclideanSpace ℂ (Fin n)

example {n : ℕ} (F : E(n) → E(n)) (U : Set E(n))
    (hU : IsOpen U) (hF : ∀ x ∈ U, DifferentiableAt ℝ F x) (hinj : InjOn F U)
    (ρ : E(n) → ℝ≥0∞) (hρ : Measurable ρ) :
    ((volume.restrict U).withDensity
      (fun x ↦ ENNReal.ofReal |(fderiv ℝ F x).det| * ρ (F x))).map F =
      (volume.restrict (F '' U)).withDensity ρ :=
  map_withDensity_real_jacobian F U hU hF hinj ρ hρ
assert_no_sorry LeanGeometry.Kahler.map_withDensity_real_jacobian
