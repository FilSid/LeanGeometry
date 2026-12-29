module

import LeanGeometry.Bridges.Kahler.DriftComparisonBarrierChain
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f p r : FunR) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hr : ⇑r = g ∘ p) (x : X) :
    hw.driftLaplacian f r x = deriv g (p x) * hw.driftLaplacian f p x +
      deriv (deriv g) (p x) * hw.gradientSq p x :=
  hw.driftLaplacian_comp f p r hg hr x

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.driftLaplacian_comp
