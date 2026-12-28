module

import LeanGeometry.Geometry.Kahler.LaurentCoaction
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open scoped TensorProduct

variable {l : ℕ}
local notation "G" => (Fin l → ℂˣ)
local notation "K" => (Fin l → ℤ)
local notation "L" => AddMonoidAlgebra ℂ K

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

example (g : G) (s : M) (p : L) :
    splitTorusEval M g (s ⊗ₜ[ℂ] p) = laurentEval g p • s := rfl

example (x : M ⊗[ℂ] L) (δ : ℂ → G) (w : Fin l → ℝ)
    (hδ : ∀ z i, (δ z i : ℂ) = Complex.exp (w i * z)) :
    ∃ (S : Finset (G →* ℂ)) (u : (G →* ℂ) → M),
      (∀ g, splitTorusEval M g x = ∑ ξ ∈ S, ξ g • u ξ) ∧
      (∀ ξ ∈ S, ∃ r : ℝ, ∀ z, ξ (δ z) = Complex.exp (r * z)) :=
  exists_character_expansion x δ w hδ

example (B : G →* Module.End ℂ M)
    (ρ : M →ₗ[ℂ] M ⊗[ℂ] L) (hρ : ∀ g s, B g s = splitTorusEval M g (ρ s))
    (δ : ℂ → G) (w : Fin l → ℝ) (hδ : ∀ z i, (δ z i : ℂ) = Complex.exp (w i * z)) :
    ∀ s : M, ∃ (S : Finset (G →* ℂ)) (u : (G →* ℂ) → M),
      (∀ g, B g s = ∑ ξ ∈ S, ξ g • u ξ) ∧
      (∀ ξ ∈ S, ∃ r : ℝ, ∀ t : ℝ, ξ (δ t) = (Real.exp (r * t) : ℂ)) :=
  section_orbits_of_laurent B ρ hρ δ w hδ

assert_no_sorry LeanGeometry.Kahler.laurentEval
assert_no_sorry LeanGeometry.Kahler.splitTorusEval
assert_no_sorry LeanGeometry.Kahler.exists_character_expansion
assert_no_sorry LeanGeometry.Kahler.section_orbits_of_laurent
