module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Smooth.Field
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.RegularLocalRing.Smooth

/-! # Codimension of the nonsmooth locus

In a finite type normal domain over a perfect field, the nonsmooth locus
is closed and every prime in it has height at least two. The ideal used
here need not be prime, so the estimate applies to a reducible locus.
-/

public section
namespace LeanGeometry.Kahler

open scoped ENat

variable (k R : Type*) [Field k] [PerfectField k] [CommRing R] [IsDomain R]
  [IsIntegrallyClosed R] [Algebra k R] [Algebra.FiniteType k R]

private theorem smooth_of_height_le_one (P : Ideal R) [P.IsPrime] (hP : P.height ≤ 1) :
    Algebra.IsSmoothAt k P := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  let A := Localization.AtPrime P
  have : IsPrincipalIdealRing A :=
    IsLocalization.AtPrime.isPrincipalIdealRing_of_height_le_one hP A
  have : Algebra.EssFiniteType k A := inferInstance
  have : Algebra.EssFiniteType k (IsLocalRing.ResidueField A) := .comp k A _
  exact TauCeti.formallySmooth_of_isRegularLocalRing

/-- The complement of the smooth locus of a normal affine variety over
a perfect field is cut out by an ideal of height at least two. -/
theorem exists_singular_ideal :
    ∃ I : Ideal R, (2 : ℕ∞) ≤ I.height ∧
      (Algebra.smoothLocus k R)ᶜ = PrimeSpectrum.zeroLocus I := by
  have : Algebra.FinitePresentation k R := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp
    (Algebra.isOpen_smoothLocus (R := k) (A := R)).isClosed_compl
  refine ⟨I, ?_, hI⟩
  rw [Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun P hP ↦ ?_
  have := hP.isPrime
  rw [← one_add_one_eq_two, ENat.add_one_le_iff ENat.one_ne_top]
  refine lt_of_not_ge fun hle ↦ ?_
  have hbad : (⟨P, inferInstance⟩ : PrimeSpectrum R) ∈ (Algebra.smoothLocus k R)ᶜ := by
    rw [hI, PrimeSpectrum.mem_zeroLocus]
    exact hP.le
  exact hbad (smooth_of_height_le_one k R P hle)

end LeanGeometry.Kahler
