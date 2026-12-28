module

import LeanGeometry.Geometry.Kahler.ScalarOrbit
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

example (hs : IsKahlerRicciShrinker w f a) :
    Continuous hs.positive.scalar ∧
    ∃ R : X → ℝ, Continuous R ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target →
        let Q := hs.positive.chartGradient f e z
        R (e.val.symm z) = hs.positive.ricci.val e z ![Q,Complex.I • Q]) ∧
      ∀ (γ : ℝ → X) (U : Set ℝ), hs.positive.IsGradientCurveOn f γ U →
        ∀ t ∈ U, HasDerivAt (hs.positive.scalar ∘ γ) (R (γ t)) t := by
  exact hs.scalar_orbit

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.scalar_orbit
