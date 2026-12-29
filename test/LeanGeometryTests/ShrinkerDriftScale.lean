module

import LeanGeometry.Geometry.Kahler.ShrinkerDrift
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    (hw : IsPositiveForm w) {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
    (he : hw.ricci + ddC n X f = a • w)

include he in
example (x : X) :
    hw.driftLaplacian f f x = 2 * (a * n - hw.scalar x) - hw.gradientSq f x :=
  hw.driftLaplacian_self_of_soliton he x

include he in
example [PreconnectedSpace X]
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z) :
    ∃ C : ℝ, ∀ x, hw.gradientSq f x + 2 * hw.scalar x - 2 * a * f x = C ∧
      hw.driftLaplacian f f x = (2 * a * n - C) - 2 * a * f x :=
  hw.exists_hamilton_drift he ha

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.driftLaplacian_self_of_soliton
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_hamilton_drift
