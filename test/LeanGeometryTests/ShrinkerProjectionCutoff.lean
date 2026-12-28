module

import LeanGeometry.Geometry.Kahler.ProjectionCutoff
import Mathlib.Util.AssertNoSorry

/-! # Holomorphic projection cutoffs in any dimension -/

open LeanGeometry.Kahler KAWA Filter
open scoped ContDiff Manifold

variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "W" => (Fin m → ℂ)

example (u : X → W) (hu : ∀ (e : Chart n X) z, z ∈ e.val.target →
    ContDiffAt ℂ ω (u ∘ e.val.symm) z) (P : MvPolynomial (Fin m) ℂ)
    (x : X) (hx : MvPolynomial.eval (u x) P ≠ 0) (i : Fin m) :
    ∀ᶠ j in atTop, projectionCutoff u hu P j x * smoothProjectionSq u hu i x = ‖u x i‖ ^ 2 := by
  filter_upwards [projectionCutoff_eventually_one u hu P hx] with j hj
  rw [hj, one_mul, smoothProjectionSq_apply]

assert_no_sorry LeanGeometry.Kahler.polynomial_transition_contDiff
assert_no_sorry LeanGeometry.Kahler.polynomial_transition_eventually_zero
assert_no_sorry LeanGeometry.Kahler.contMDiff_comp_projection
assert_no_sorry LeanGeometry.Kahler.smoothProjectionSq
assert_no_sorry LeanGeometry.Kahler.smoothProjectionSq_apply
assert_no_sorry LeanGeometry.Kahler.projectionCutoff
assert_no_sorry LeanGeometry.Kahler.projectionCutoff_apply
assert_no_sorry LeanGeometry.Kahler.projectionCutoff_bounds
assert_no_sorry LeanGeometry.Kahler.projectionCutoff_eventually_one
