module

import LeanGeometry.Bridges.Kahler.FiniteLinearIntegral
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler

open MeasureTheory Function

variable {n : ℕ}
local notation "E" => (Fin n → ℂ)

variable {S : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ}

variable {H : Type*} [Group H] (ρ : ContRepresentation ℂ H (Fin n → ℂ))

example {A : E → E} {A' : E → E →L[ℝ] E} {g : E → ℂ}
    (hs : MeasurableSet S) (hA : ∀ x ∈ S, HasFDerivAt A (A' x) x) (hi : Set.InjOn A S)
    (he : ∀ x ∈ S, f x = |(A' x).det| • g (A x)) :
    (∫ y in A '' S, g y) = ∫ x in S, f x :=
  setIntegral_image_eq_of_abs_det_smul hs hA hi he

example [Finite H] (hs : MeasurableSet S)
    (hd : Pairwise (Disjoint on fun g ↦ ρ g '' S)) (hf : Integrable f)
    (he : ∀ g : H, ∀ x ∈ S, f x = |((ρ g).restrictScalars ℝ).det| • f (ρ g x)) :
    (∀ g : H, (∫ x in ρ g '' S, f x) = ∫ x in S, f x) ∧
    (Nat.card H : ℝ)⁻¹ • (∫ x in ⋃ g : H, ρ g '' S, f x) = ∫ x in S, f x :=
  ⟨fun g ↦ setIntegral_image_contRepresentation_eq ρ g hs (he g),
    inv_card_smul_setIntegral_iUnion_image ρ hs hd hf he⟩

end LeanGeometry.Kahler

assert_no_sorry LeanGeometry.Kahler.setIntegral_image_eq_of_abs_det_smul
assert_no_sorry LeanGeometry.Kahler.setIntegral_image_contRepresentation_eq
assert_no_sorry LeanGeometry.Kahler.inv_card_smul_setIntegral_iUnion_image
