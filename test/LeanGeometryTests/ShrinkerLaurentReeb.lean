module

import LeanGeometry.Geometry.Kahler.LaurentReeb
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open scoped TensorProduct

variable {l : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
local notation "G" => (Fin l → ℂˣ)
local notation "L" => AddMonoidAlgebra ℂ (Fin l → ℤ)

example (A : G →* (R →ₐ[ℂ] R))
    (ρ : R →ₗ[ℂ] R ⊗[ℂ] L) (hρ : ∀ g a, A g a = splitTorusEval R g (ρ a))
    (δ : ℂ → G) (w : Fin l → ℝ) (hδ : ∀ z i, (δ z i : ℂ) = Complex.exp (w i * z))
    (hpos : ∀ (ξ : G →* ℂ) (r : ℝ) (a : R), a ≠ 0 → ξ ≠ 1 →
      (∀ g, A g a = ξ g • a) → (∀ z, ξ (δ z) = Complex.exp (r * z)) → 0 < r) :
    HasReebDecomposition A (fun t ↦ δ t) :=
  hasReebDecomposition_of_laurent A ρ hρ δ w hδ hpos

assert_no_sorry LeanGeometry.Kahler.hasReebDecomposition_of_laurent
