module

public import LeanGeometry.Bridges.Kahler.SingularProjectionHeight
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
import LeanGeometry.Geometry.Kahler.SingularProjectionFinite
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient

/-! # Projection of the singular locus to codimension two

Apply Noether normalization to the whole singular locus. The dimension
estimate for arbitrary ideals ensures that one extra regular function can
be appended while the differential still has nonzero kernel on the smooth
locus. In particular this construction includes isolated singularities.
-/

public section
namespace LeanGeometry.Kahler

open Ideal Set
open scoped ENat

variable {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra ℂ R]
  [Algebra.FiniteType ℂ R]

/-- On an affine normal complex variety of dimension `n` with a singular
point, one can choose a family of at most `n - 2` regular functions with
finite common fibres on the singular complex points. -/
theorem exists_finite_singular_projection {n : ℕ} (hd : ringKrullDim R = n)
    (h : ∃ χ : R →ₐ[ℂ] ℂ, (⟨RingHom.ker χ.toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∉
      Algebra.smoothLocus ℂ R) :
    ∃ s : ℕ, s + 1 < n ∧ ∃ u : Fin s → R, ∀ y : Fin s → ℂ,
      {χ : R →ₐ[ℂ] ℂ | (⟨RingHom.ker χ.toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∉
        Algebra.smoothLocus ℂ R ∧ ∀ i, χ (u i) = y i}.Finite := by
  obtain ⟨I, hht, hI⟩ := exists_singular_ideal ℂ R
  have he (χ : R →ₐ[ℂ] ℂ) :
      (⟨RingHom.ker χ.toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∉
        Algebra.smoothLocus ℂ R ↔ I ≤ RingHom.ker χ.toRingHom := by
    rw [← Set.mem_compl_iff, hI, PrimeSpectrum.mem_zeroLocus]
    rfl
  obtain ⟨χ, hχ⟩ := h
  have hn : I ≠ ⊤ :=
    ne_top_of_le_ne_top (RingHom.ker_isPrime χ.toRingHom).ne_top ((he χ).mp hχ)
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hn
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg ℂ (R ⧸ I)
  obtain ⟨u, hu⟩ := exists_finite_projection_of_quotient I g hfin
  refine ⟨s, ?_, u, fun y ↦ (hu y).subset ?_⟩
  · have hdim := TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
      g.toRingHom hinj hfin.to_isIntegral
    have hle := Ideal.height_add_ringKrullDim_quotient_le I
    rw [hd, hdim, Nat.card_fin] at hle
    have hsum := (add_le_add_left (WithBot.coe_le_coe.mpr hht) (s : WithBot ℕ∞)).trans hle
    have hnat : 2 + s ≤ n := by exact_mod_cast hsum
    omega
  · rintro ψ ⟨hψ, hy⟩
    exact ⟨(he ψ).mp hψ, hy⟩

/-- Transfer the finite singular fibre to an ambient space of complex
points. Only injectivity of evaluation and the description of the
regular locus are required for this transfer. -/
theorem exists_finite_singular_projection_on {X Y : Type*}
    (χ : Y → R →ₐ[ℂ] ℂ) (hχ : Function.Injective χ) (j : X → Y)
    (hsmooth : range j = {y | (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ :
      PrimeSpectrum R) ∈ Algebra.smoothLocus ℂ R})
    {n : ℕ} (hd : ringKrullDim R = n) {o : Y} (ho : o ∉ range j) :
    ∃ s : ℕ, s + 1 < n ∧ ∃ u : Fin s → R,
      {y | y ∉ range j ∧ (fun i ↦ χ y (u i)) = (fun i ↦ χ o (u i))}.Finite := by
  rw [hsmooth] at ho ⊢
  obtain ⟨s, hs, u, hu⟩ := exists_finite_singular_projection hd ⟨χ o, ho⟩
  refine ⟨s, hs, u, ((hu (χ o ∘ u)).preimage hχ.injOn).subset ?_⟩
  rintro y ⟨hy, he⟩
  exact ⟨hy, fun i ↦ congrFun he i⟩

end LeanGeometry.Kahler
