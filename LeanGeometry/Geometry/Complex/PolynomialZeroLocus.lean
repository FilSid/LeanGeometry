module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.RingTheory.Polynomial.Basic

/-! # Finite holomorphic equations for a polynomial zero locus -/

namespace LeanGeometry

open MvPolynomial
open scoped ContDiff

/-- Evaluation of a complex polynomial in finitely many variables is holomorphic. -/
public theorem contDiff_aeval_mvPolynomial {J : Type*} [Fintype J] (p : MvPolynomial J ℂ) :
    ContDiff ℂ ω (fun y : J → ℂ ↦ aeval y p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact contDiff_const
  | add p q hp hq =>
    simp only [_root_.map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul (contDiff_apply ℂ (fun _ ↦ ℂ) i)

/-- A polynomial ideal in finitely many variables defines its zero locus
by finitely many holomorphic equations. -/
public theorem exists_finset_zeroLocus_contDiff {J : Type*} [Fintype J]
    (I : Ideal (MvPolynomial J ℂ)) :
    ∃ s : Finset (MvPolynomial J ℂ),
      zeroLocus ℂ I = {y : J → ℂ | ∀ p ∈ s, aeval y p = 0} ∧
      ∀ p ∈ s, ContDiff ℂ ω (fun y : J → ℂ ↦ aeval y p) := by
  obtain ⟨s, hs⟩ := I.fg_of_isNoetherianRing
  refine ⟨s, ?_, fun p _ ↦ contDiff_aeval_mvPolynomial p⟩
  rw [← hs]
  exact zeroLocus_span (K := ℂ) (s : Set (MvPolynomial J ℂ))

end LeanGeometry
