module

import LeanGeometry.Geometry.Kahler.ConeSublevelCutoff
import Mathlib.Util.AssertNoSorry

/-! # Vanishing of the cutoff outside the outer sublevel -/

open LeanGeometry.Kahler Real
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯

example (f ℓ : FunR) (b : ℝ) (j : ℕ) (x : X) :
    sublevelCutoff f ℓ b j x =
      smoothTransition (b + 2 - f x) * smoothTransition (1 + ℓ x / (j + 1 : ℝ)) :=
  sublevelCutoff_apply f ℓ b j x

example (f ℓ : FunR) {b : ℝ} (j : ℕ) {x : X} (hx : b + 2 ≤ f x) :
    sublevelCutoff f ℓ b j x = 0 := by
  rw [sublevelCutoff_apply, smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx), zero_mul]

assert_no_sorry LeanGeometry.Kahler.sublevelCutoff
assert_no_sorry LeanGeometry.Kahler.sublevelCutoff_apply
