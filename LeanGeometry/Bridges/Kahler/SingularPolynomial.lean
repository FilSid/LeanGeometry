module

public import LeanGeometry.Bridges.Kahler.SingularProjectionHeight
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient

/-! # A polynomial vanishing on the projected singular locus

Use the height bound on the ideal of the whole singular locus. If no
nonzero polynomial has image in this ideal, enlarge the ideal to a
prime with the same property. The induced algebraically independent
family in the resulting domain contradicts the dimension bound.
-/

public section
namespace LeanGeometry.Kahler

open Ideal MvPolynomial
open scoped ENat

variable {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra ℂ R] [Algebra.FiniteType ℂ R] {n m : ℕ}

/-- For a normal affine variety of complex dimension `n`, any family of
at least `n - 1` regular functions satisfies a common nonzero polynomial
relation on all singular complex points. No nonemptiness assumption on
the singular locus is needed. -/
theorem exists_polynomial_vanishing_on_singular (hd : ringKrullDim R = n) (hm : n ≤ m + 1)
    (u : Fin m → R) :
    ∃ P : MvPolynomial (Fin m) ℂ, P ≠ 0 ∧ ∀ χ : R →ₐ[ℂ] ℂ,
      (⟨RingHom.ker χ.toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∉
        Algebra.smoothLocus ℂ R → eval (χ ∘ u) P = 0 := by
  obtain ⟨I, hht, hI⟩ := exists_singular_ideal ℂ R
  by_contra! h
  have hker : I.comap (aeval u : MvPolynomial (Fin m) ℂ →ₐ[ℂ] R) ≤ ⊥ := by
    intro P hP
    change P = 0
    by_contra hp
    obtain ⟨χ, hχ, hn⟩ := h P hp
    rw [← Set.mem_compl_iff, hI, PrimeSpectrum.mem_zeroLocus] at hχ
    have he : χ (aeval u P) = 0 := hχ hP
    rw [comp_aeval_apply] at he
    exact hn he
  obtain ⟨Q, hQ, hprime, hdis⟩ := Ideal.exists_ideal_comap_le_prime ⊥ I hker
  let v : Fin m → R ⧸ Q := fun i ↦ Ideal.Quotient.mkₐ ℂ Q (u i)
  have hi : AlgebraicIndependent ℂ v := by
    rw [algebraicIndependent_iff_injective_aeval]
    refine (injective_iff_map_eq_zero _).mpr fun P hp ↦ ?_
    unfold v at hp
    rw [← comp_aeval_apply] at hp
    have hP : aeval u P ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp hp
    exact hdis hP
  have hl : m ≤ (Algebra.trdeg ℂ (R ⧸ Q)).toNat := by
    have hf : Algebra.trdeg ℂ (R ⧸ Q) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
    simpa using Cardinal.toNat_le_toNat hi.lift_cardinalMk_le_trdeg (by simpa using hf)
  have hle := Ideal.height_add_ringKrullDim_quotient_le Q
  rw [hd, TauCeti.ringKrullDim_eq_toNat_trdeg ℂ] at hle
  have hQht := hht.trans (Ideal.height_mono hQ)
  have hsum := (add_le_add_left (WithBot.coe_le_coe.mpr hQht)
    ((Algebra.trdeg ℂ (R ⧸ Q)).toNat : WithBot ℕ∞)).trans hle
  have hnat : 2 + (Algebra.trdeg ℂ (R ⧸ Q)).toNat ≤ n := by exact_mod_cast hsum
  omega

end LeanGeometry.Kahler
