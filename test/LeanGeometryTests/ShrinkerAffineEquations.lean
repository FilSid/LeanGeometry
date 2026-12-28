module

import LeanGeometry.Geometry.Kahler.ConeAffineEquations
import Mathlib.Util.AssertNoSorry

/-! Test the complex points of the smooth locus with the original generators.
No finite type or finite presentation instance is supplied explicitly. -/

open LeanGeometry.Kahler Set MvPolynomial

variable {d : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]

example (S : Set (MvPolynomial (Fin d) ℂ)) :
    ∃ (N : ℕ) (h : Fin N → MvPolynomial (Fin d) ℂ), ∀ z,
      (∀ p ∈ S, eval z p = 0) ↔ ∀ i, eval z (h i) = 0 := by
  obtain ⟨N, h, he⟩ := finite_polynomial_equations S
  exact ⟨N, h, fun z ↦ by simpa using not_congr (he z)⟩

example (q₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range q₀) = ⊤)
    {Y : Type*} (χ : Y → R →ₐ[ℂ] ℂ) {q : Y → Fin d → ℂ}
    (hcoord : ∀ y k, q y k = χ y (q₀ k))
    {X : Type*} (j : X → Y)
    (hsmooth : range j = {y |
      (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
        Algebra.smoothLocus ℂ R}) (a : R) :
    ∃ (N : ℕ) (h : Fin N → MvPolynomial (Fin d) ℂ) (p : MvPolynomial (Fin d) ℂ),
      (∀ y, χ y a = eval (q y) p) ∧ ∀ y, y ∈ range j ↔ ∃ i, eval (q y) (h i) ≠ 0 := by
  obtain ⟨p, hp⟩ := exists_polynomial_evaluation q₀ hgen χ hcoord a
  obtain ⟨N, h, he⟩ := exists_equations_of_smoothLocus q₀ hgen χ hcoord j hsmooth
  exact ⟨N, h, p, hp, he⟩

assert_no_sorry LeanGeometry.Kahler.finite_polynomial_equations
assert_no_sorry LeanGeometry.Kahler.exists_polynomial_evaluation
assert_no_sorry LeanGeometry.Kahler.exists_equations_of_smoothLocus
