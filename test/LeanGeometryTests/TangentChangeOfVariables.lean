module

import LeanGeometry.Bridges.Kahler.TangentChangeOfVariables
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler

open MeasureTheory

variable {m : ℕ}
local notation "V" => (Fin m → ℂ)

assert_no_sorry integrableOn_image_iff_and_setIntegral_eq

example {D : Submodule ℂ (Fin (m + 1) → ℂ)} (B₁ B₂ : D ≃L[ℂ] V)
    {S : Set V} {f g : V → ℂ} (hs : MeasurableSet S)
    (he : ∀ p ∈ S, f p =
      |((B₁.symm.trans B₂).toContinuousLinearMap.restrictScalars ℝ).det| • g (B₂ (B₁.symm p))) :
    (IntegrableOn g (B₂ '' (B₁.symm '' S)) ↔ IntegrableOn f S) ∧
      (∫ y in B₂ '' (B₁.symm '' S), g y) = ∫ x in S, f x := by
  rw [Set.image_image]
  exact integrableOn_image_iff_and_setIntegral_eq (B₁.symm.trans B₂) hs he

end LeanGeometry.Kahler
