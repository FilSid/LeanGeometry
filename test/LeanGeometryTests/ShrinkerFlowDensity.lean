module

import LeanGeometry.Geometry.Kahler.FlowDensity
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open Function Set Real
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

example (Φ : Flow ℝ X) {q : X → ℝ} (hq : Continuous q) :
    ∃ ρ : ℝ → X → ℝ, Continuous (uncurry ρ) ∧
      (∀ t x, ρ t x = exp (∫ s in 0..t, q (Φ s x))) ∧
      (∀ t x, 0 < ρ t x) ∧ (∀ x, ρ 0 x = 1) ∧
      (∀ t s x, ρ (t + s) x = ρ t (Φ s x) * ρ s x) ∧
      (∀ t x, HasDerivAt (fun s ↦ ρ s x) (q (Φ t x) * ρ t x) t) ∧
      ∀ (x : X) (u : ℝ → ℝ), (∀ t, HasDerivAt u (q (Φ t x) * u t) t) →
        ∀ t, u t = ρ t x * u 0 := by
  exact exists_flow_density Φ hq

assert_no_sorry LeanGeometry.Kahler.exists_flow_density
