module

import LeanGeometry.Geometry.Kahler.GradientPullback
import LeanGeometry.Geometry.Kahler.RicciShrinker
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff

-- Apply to one complete shrinking metric and its own gradient flow.
-- The Hamilton identity allows any additive choice for the potential.
example {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a c : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hid : ∀ x, hs.positive.gradientSq f x + c = 2 * a * f x)
    (Φ : Flow ℝ X)
    (hflow : ∀ x t (g : Chart n X), Φ t x ∈ g.val.source →
      HasDerivAt (fun s ↦ g.val (Φ s x)) (hs.positive.chartGradient f g (g.val (Φ t x))) t)
    (hreg : ∀ (t : ℝ) (e g : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ g.val.source →
      let F := fun s ↦ g.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (e : Chart n X) {z : Fin n → ℂ} (hz : z ∈ e.val.target) (v : Fin n → ℂ) :
    0 ≤ hs.positive.ricci.val e z ![v,Complex.I • v] :=
  hs.positive.ricci_nonneg_of_gradient_flow hs.scale_pos hs.equation
    (fun x ↦ eq_sub_of_add_eq (hid x)) Φ hflow hreg e hz v

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ricci_nonneg_of_gradient_flow
