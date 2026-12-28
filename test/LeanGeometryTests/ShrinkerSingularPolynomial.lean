module

import LeanGeometry.Bridges.Kahler.SingularPolynomial
import Mathlib.Util.AssertNoSorry

/-! # A short projection test using arbitrary regular coordinates -/

open LeanGeometry.Kahler MvPolynomial Set

example {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra ℂ R] [Algebra.FiniteType ℂ R] {n : ℕ} (hd : ringKrullDim R = n)
    {X Y : Type*} (j : X → Y) (χ : Y → R →ₐ[ℂ] ℂ)
    (hsmooth : range j = {y | (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ :
      PrimeSpectrum R) ∈ Algebra.smoothLocus ℂ R})
    (u : Fin (n - 1) → R) :
    ∃ P : MvPolynomial (Fin (n - 1)) ℂ, P ≠ 0 ∧ ∀ y ∉ range j, eval (χ y ∘ u) P = 0 := by
  obtain ⟨P, hp, h⟩ := exists_polynomial_vanishing_on_singular hd (by omega) u
  rw [hsmooth]
  exact ⟨P, hp, fun y ↦ h (χ y)⟩

assert_no_sorry LeanGeometry.Kahler.exists_polynomial_vanishing_on_singular
