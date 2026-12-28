module

import LeanGeometry.Geometry.Kahler.CartierWeights
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler

variable {G : Type*} [CommGroup G] {M : Type*} [AddCommGroup M] [Module ℂ M]

example (B : G →* Module.End ℂ M) (s : M)
    (S : Finset (G →* ℂ)) (u : (G →* ℂ) → M)
    (h : ∀ g, B g s = ∑ ξ ∈ S, ξ g • u ξ) (g : G) :
    ∀ ξ ∈ S, B g (u ξ) = ξ g • u ξ :=
  eigen_of_character_expansion B s S u h g

example (B : G →* Module.End ℂ M) (δ : ℝ → G) (s : M)
    (S : Finset (G →* ℂ)) (u : (G →* ℂ) → M)
    (h : ∀ g, B g s = ∑ ξ ∈ S, ξ g • u ξ)
    (hr : ∀ ξ ∈ S, ∃ r : ℝ, ∀ t, ξ (δ t) = (Real.exp (r * t) : ℂ)) :
    ∃ (N : ℕ) (v : Fin N → M) (r : Fin N → ℝ), (∑ i, v i) = s ∧
      ∀ i t, B (δ t) (v i) = (Real.exp (r i * t) : ℂ) • v i :=
  exists_eigensections_of_character_expansion B δ s S u h hr

assert_no_sorry LeanGeometry.Kahler.eigen_of_character_expansion
assert_no_sorry LeanGeometry.Kahler.exists_eigensections_of_character_expansion
