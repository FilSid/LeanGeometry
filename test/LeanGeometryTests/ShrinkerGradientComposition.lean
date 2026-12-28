module

import LeanGeometry.Geometry.Kahler.GradientComposition
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f r T : FunR)
    {g : ℝ → ℝ} {d : ℝ} {x : X} (he : ⇑T =ᶠ[𝓝 x] g ∘ f) (h : HasDerivAt g d (f x)) :
    hw.gradientPair T r x = d * hw.gradientPair f r x := by
  exact hw.gradientPair_comp_left f r T he h

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientPair_comp_left
