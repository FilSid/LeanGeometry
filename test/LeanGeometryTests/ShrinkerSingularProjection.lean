module

import LeanGeometry.Bridges.Kahler.SingularProjection
import Mathlib.Util.AssertNoSorry

/-! # A finite singular fibre through a specified singular complex point -/

open LeanGeometry.Kahler Set

example {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra ℂ R]
    [Algebra.FiniteType ℂ R] {n : ℕ} (hd : ringKrullDim R = n) (p : R →ₐ[ℂ] ℂ)
    (hp : (⟨RingHom.ker p.toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∉
      Algebra.smoothLocus ℂ R) :
    ∃ s : ℕ, s + 1 < n ∧ ∃ u : Fin s → R,
      {χ : R →ₐ[ℂ] ℂ | (⟨RingHom.ker χ.toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∉
        Algebra.smoothLocus ℂ R ∧ ∀ i, χ (u i) = p (u i)}.Finite := by
  obtain ⟨s, hs, u, hu⟩ := exists_finite_singular_projection hd ⟨p, hp⟩
  exact ⟨s, hs, u, hu (p ∘ u)⟩

example {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra ℂ R]
    [Algebra.FiniteType ℂ R] {n : ℕ} (hd : ringKrullDim R = n)
    {X Y : Type*} (χ : Y → R →ₐ[ℂ] ℂ) (hχ : Function.Injective χ) (j : X → Y)
    (hsmooth : range j = {y | (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ :
      PrimeSpectrum R) ∈ Algebra.smoothLocus ℂ R})
    {o : Y} (ho : o ∉ range j) :
    ∃ s : ℕ, s + 1 < n ∧ ∃ u : Fin s → R,
      {y | y ∉ range j ∧ χ y ∘ u = χ o ∘ u}.Finite :=
  exists_finite_singular_projection_on χ hχ j hsmooth hd ho

assert_no_sorry LeanGeometry.Kahler.exists_finite_singular_projection
assert_no_sorry LeanGeometry.Kahler.exists_finite_singular_projection_on
