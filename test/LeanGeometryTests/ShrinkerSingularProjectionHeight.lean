module

import LeanGeometry.Bridges.Kahler.SingularProjectionHeight
import Mathlib.Basic.Complex.Basic
import Mathlib.Util.AssertNoSorry

/-! # The singular ideal tested at complex characters -/

open LeanGeometry.Kahler
open scoped ENat

example {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra ℂ R]
    [Algebra.FiniteType ℂ R] :
    ∃ I : Ideal R, (2 : ℕ∞) ≤ I.height ∧ ∀ χ : R →ₐ[ℂ] ℂ,
      (⟨RingHom.ker χ.toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∉
        Algebra.smoothLocus ℂ R ↔ I ≤ RingHom.ker χ.toRingHom := by
  obtain ⟨I, hht, hI⟩ := exists_singular_ideal ℂ R
  refine ⟨I, hht, fun χ ↦ ?_⟩
  rw [← Set.mem_compl_iff, hI, PrimeSpectrum.mem_zeroLocus]
  rfl

assert_no_sorry LeanGeometry.Kahler.exists_singular_ideal
