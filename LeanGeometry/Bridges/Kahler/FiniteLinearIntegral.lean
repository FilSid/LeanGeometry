module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.RepresentationTheory.Continuous.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! # Integration over disjoint translates of a measurable sheet

A density transforming by the absolute real Jacobian has the same integral
on each translate. Division by the group order recovers the sheet integral.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory Function

variable {n : ℕ}
local notation "E" => (Fin n → ℂ)

variable {S : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ}

/-- A pointwise change of density suffices for equality of the two integrals. -/
theorem setIntegral_image_eq_of_abs_det_smul {A : E → E} {A' : E → E →L[ℝ] E} {g : E → ℂ}
    (hs : MeasurableSet S) (hA : ∀ x ∈ S, HasFDerivAt A (A' x) x) (hi : Set.InjOn A S)
    (he : ∀ x ∈ S, f x = |(A' x).det| • g (A x)) :
    (∫ y in A '' S, g y) = ∫ x in S, f x := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun x hx ↦ (hA x hx).hasFDerivWithinAt) hi g]
  exact setIntegral_congr_fun hs fun x hx ↦ (he x hx).symm

variable {H : Type*} [Group H] (ρ : ContRepresentation ℂ H (Fin n → ℂ))

private theorem injective_contRepresentation_apply (g : H) : Injective (ρ g) := by
  have h : LeftInverse (ρ g⁻¹) (ρ g) := by
    intro x
    simpa only [inv_inv] using ContRepresentation.apply_inv_apply ℂ E ρ g⁻¹ x
  exact h.injective

/-- The real Jacobian of a single complex linear translate gives its
change of density. The group need not be finite. -/
theorem setIntegral_image_contRepresentation_eq (g : H) (hs : MeasurableSet S)
    (he : ∀ x ∈ S, f x = |((ρ g).restrictScalars ℝ).det| • f (ρ g x)) :
    (∫ x in ρ g '' S, f x) = ∫ x in S, f x :=
  setIntegral_image_eq_of_abs_det_smul (A' := fun _ ↦ (ρ g).restrictScalars ℝ) hs
    (fun _ _ ↦ ((ρ g).restrictScalars ℝ).hasFDerivAt)
    (injective_contRepresentation_apply ρ g).injOn he

/-- A measurable sheet with pairwise disjoint translates computes the
integral over its saturation divided by the order of the group. -/
theorem inv_card_smul_setIntegral_iUnion_image [Finite H] (hs : MeasurableSet S)
    (hd : Pairwise (Disjoint on fun g ↦ ρ g '' S)) (hf : Integrable f)
    (he : ∀ g : H, ∀ x ∈ S, f x = |((ρ g).restrictScalars ℝ).det| • f (ρ g x)) :
    (Nat.card H : ℝ)⁻¹ • (∫ x in ⋃ g : H, ρ g '' S, f x) = ∫ x in S, f x := by
  let := Fintype.ofFinite H
  have hm (g : H) : MeasurableSet (ρ g '' S) :=
    hs.image_of_continuousOn_injOn (ρ g).continuous.continuousOn
      (injective_contRepresentation_apply ρ g).injOn
  have ht (g : H) := setIntegral_image_contRepresentation_eq ρ g hs (he g)
  have hc : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [integral_iUnion_fintype hm hd (fun _ ↦ hf.integrableOn), Nat.card_eq_fintype_card]
  simp_rw [ht]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hc]

end LeanGeometry.Kahler
