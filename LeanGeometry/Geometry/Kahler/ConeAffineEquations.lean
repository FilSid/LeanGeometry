module

public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.FinitePresentation
import Mathlib.Data.Fintype.EquivFin

/-! # Equations for the complement of the smooth locus

The chosen coordinates generate the complex algebra. The smooth locus
of its prime spectrum is open by finite presentation. Pull back the
closed complement along evaluation at complex points and choose finitely
many equations using the Hilbert basis theorem.
-/

public section
namespace LeanGeometry.Kahler

open Set MvPolynomial

variable {d : ℕ}
local notation "P" => MvPolynomial (Fin d) ℂ

private theorem nonzero_iff (S : Set P) (z : Fin d → ℂ) :
    (∃ p ∈ S, eval z p ≠ 0) ↔ ¬ Ideal.span S ≤ RingHom.ker (eval z) := by
  rw [Ideal.span_le]
  simp [Set.subset_def, RingHom.mem_ker]

/-- Any collection of polynomial equations in finitely many complex
coordinates has the same common zero set as a finite family. -/
theorem finite_polynomial_equations (S : Set P) :
    ∃ (N : ℕ) (h : Fin N → P), ∀ z,
      (∃ p ∈ S, eval z p ≠ 0) ↔ ∃ i, eval z (h i) ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := (inferInstance : IsNoetherianRing P).noetherian (Ideal.span S)
  let e := (Fintype.equivFin ↥T).symm
  refine ⟨Fintype.card ↥T, fun i ↦ (e i).val, fun z ↦ ?_⟩
  have he : Ideal.span (T : Set P) = Ideal.span S := hT
  rw [nonzero_iff, ← he, ← nonzero_iff]
  exact (show (∃ p ∈ (T : Set P), eval z p ≠ 0) ↔ ∃ p : ↥T, eval z p.val ≠ 0 from
    ⟨fun ⟨p, hp, h⟩ ↦ ⟨⟨p, hp⟩, h⟩, fun ⟨p, h⟩ ↦ ⟨p.val, p.property, h⟩⟩).trans
    (e.surjective.exists (p := fun p ↦ eval z p.val ≠ 0))

variable {R : Type*} [CommRing R] [Algebra ℂ R] (q₀ : Fin d → R)
    (hgen : Algebra.adjoin ℂ (range q₀) = ⊤)
    {Y : Type*} (χ : Y → R →ₐ[ℂ] ℂ) {q : Y → Fin d → ℂ}
    (hcoord : ∀ y k, q y k = χ y (q₀ k))

include hgen in
private theorem surjective_coordinates :
    Function.Surjective (aeval q₀ : P →ₐ[ℂ] R) := by
  rw [← AlgHom.range_eq_top, aeval_range, hgen]

include hgen hcoord

/-- One polynomial represents the evaluation of a regular function
simultaneously at all the specified complex points. -/
theorem exists_polynomial_evaluation (a : R) :
    ∃ p : P, ∀ y, χ y a = eval (q y) p := by
  obtain ⟨p, rfl⟩ := surjective_coordinates q₀ hgen a
  refine ⟨p, fun y ↦ ?_⟩
  rw [comp_aeval_apply, ← funext (hcoord y)]
  rfl

/-- Identify the complement of the regular locus by polynomial equations
in the given generators. The identification of the domain with the
complex points of the smooth locus is an explicit input. -/
theorem exists_equations_of_smoothLocus {X : Type*} (j : X → Y)
    (hsmooth : range j = {y | (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
      Algebra.smoothLocus ℂ R}) :
    ∃ (N : ℕ) (h : Fin N → P), ∀ y,
      y ∈ range j ↔ ∃ i, eval (q y) (h i) ≠ 0 := by
  have hft : Algebra.FiniteType ℂ R :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mpr ⟨d, _, surjective_coordinates q₀ hgen⟩
  have : Algebra.FinitePresentation ℂ R := Algebra.FinitePresentation.of_finiteType.mp hft
  obtain ⟨U, hU⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp
    (Algebra.isOpen_smoothLocus (R := ℂ) (A := R)).isClosed_compl
  choose p hp using exists_polynomial_evaluation q₀ hgen χ hcoord
  obtain ⟨N, h, hh⟩ := finite_polynomial_equations (p '' U)
  refine ⟨N, h, fun y ↦ ?_⟩
  rw [← hh, hsmooth, mem_ofPred_eq, ← notMem_compl_iff, hU, PrimeSpectrum.mem_zeroLocus]
  change (¬ U ⊆ (RingHom.ker (χ y).toRingHom : Set R)) ↔ _
  rw [Set.not_subset]
  constructor
  · rintro ⟨a, ha, hn⟩
    exact ⟨p a, mem_image_of_mem p ha, (hp a y) ▸ (show χ y a ≠ 0 from hn)⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, hn⟩
    exact ⟨a, ha, (show χ y a ≠ 0 by rwa [hp a y])⟩

end LeanGeometry.Kahler
