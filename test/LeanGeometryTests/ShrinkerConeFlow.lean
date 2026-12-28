module

import LeanGeometry.Geometry.Kahler.ConeFlow
import Mathlib.Util.AssertNoSorry

/-! Test the simultaneous inverse and forward formulas on the punctured space. -/

open Real Set

variable {X : Type*} [TopologicalSpace X] (Φ : Flow ℝ X) {f : X → ℝ}

example (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (h : ∀ x t, HasDerivAt (fun s ↦ f (Φ s x)) (2 * f (Φ t x)) t) :
    (∀ x t, f (Φ t x) = exp (2 * t) * f x) ∧
    ∃ e : (Ioi (0 : ℝ) × {x // √(2 * f x) = 1}) ≃ₜ X,
      (∀ r p, e (r,p) = Φ (log r.val) p.val) ∧
      (∀ x, (e.symm x).1.val = √(2 * f x)) ∧
      (∀ x, (e.symm x).2.val = Φ (-log (√(2 * f x))) x) :=
  ⟨Φ.eq_exp_mul_of_hasDerivAt h, Φ.exists_radial_homeomorph hf hp h⟩

assert_no_sorry Flow.eq_exp_mul_of_hasDerivAt
assert_no_sorry Flow.exists_radial_homeomorph
