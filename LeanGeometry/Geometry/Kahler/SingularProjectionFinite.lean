module

public import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.QuasiFinite.Basic

/-! # Finite fibres of algebraic projections on rational points

Over a field a rational point is determined by its kernel, since the
quotient identifies each element with its value in the base field.
Finiteness of the spectral fibre of a finite algebra map therefore
controls the number of rational points even for reducible quotients.
-/

public section
namespace LeanGeometry.Kahler

open Ideal

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

private noncomputable def characterPoint (χ : R →ₐ[k] k) : PrimeSpectrum R :=
  ⟨RingHom.ker χ.toRingHom, RingHom.ker_isPrime _⟩

private theorem characterPoint_injective :
    Function.Injective (characterPoint (R := R) (k := k)) := by
  intro χ ψ he
  refine AlgHom.ext fun r ↦ ?_
  have h : r - algebraMap k R (χ r) ∈ (characterPoint χ).asIdeal := by
    change χ (r - algebraMap k R (χ r)) = 0
    simp
  rw [he] at h
  change ψ (r - algebraMap k R (χ r)) = 0 at h
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at h
  exact h.symm

private theorem finite_character_fiber {A : Type*} [CommRing A] [Algebra k A]
    (g : A →ₐ[k] R) (hg : g.Finite) (y : A →ₐ[k] k) :
    {χ : R →ₐ[k] k | χ.comp g = y}.Finite := by
  let : Algebra A R := g.toRingHom.toAlgebra
  have : Module.Finite A R := hg
  have h := Algebra.QuasiFinite.finite_comap_preimage_singleton (S := R) (characterPoint y)
  refine (h.preimage characterPoint_injective.injOn).subset ?_
  intro χ hχ
  change PrimeSpectrum.comap (algebraMap A R) (characterPoint χ) = characterPoint y
  change χ.comp g = y at hχ
  rw [← hχ]
  rfl

/-- Lift the polynomial coordinates of a finite map to elements of the
ambient algebra. Their common fibres are finite on the quotient locus.
The chosen lifts may be used on the whole ambient variety. -/
theorem exists_finite_projection_of_quotient (I : Ideal R) {s : ℕ}
    (g : MvPolynomial (Fin s) k →ₐ[k] (R ⧸ I)) (hg : g.Finite) :
    ∃ u : Fin s → R, ∀ y : Fin s → k,
      {χ : R →ₐ[k] k | I ≤ RingHom.ker χ.toRingHom ∧ ∀ i, χ (u i) = y i}.Finite := by
  choose u hu using fun i ↦ Ideal.Quotient.mkₐ_surjective k I (g (MvPolynomial.X i))
  refine ⟨u, fun y ↦ ?_⟩
  have hf := finite_character_fiber g hg (MvPolynomial.aeval y)
  refine (hf.image (fun ψ ↦ ψ.comp (Ideal.Quotient.mkₐ k I))).subset ?_
  rintro χ ⟨hχ,hy⟩
  have hz : ∀ a ∈ I, χ a = 0 := fun _ ha ↦ hχ ha
  let ψ := Ideal.Quotient.liftₐ I χ hz
  have hc : ψ.comp (Ideal.Quotient.mkₐ k I) = χ := Ideal.Quotient.liftₐ_comp I χ hz
  refine ⟨ψ, ?_, hc⟩
  change ψ.comp g = MvPolynomial.aeval y
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  rw [AlgHom.comp_apply, ← hu i, ← AlgHom.comp_apply, hc, hy, MvPolynomial.aeval_X]

end LeanGeometry.Kahler
