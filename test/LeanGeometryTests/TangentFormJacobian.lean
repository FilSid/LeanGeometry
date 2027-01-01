module

import LeanGeometry.Bridges.Kahler.TangentFormJacobian
import LeanGeometry.Bridges.Kahler.PoincareLelongReflection
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler

variable {m : ℕ} {H : Type*} [Group H]

local notation "E" => (Fin (m + 1) → ℂ)
local notation "V" => (Fin m → ℂ)

variable (ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ)) (τ : ContRepresentation ℂ H (Fin m → ℂ))
    {D : Submodule ℂ (Fin (m + 1) → ℂ)} (B : D ≃L[ℂ] (Fin m → ℂ))
    (T : (Fin (m + 1) → ℂ) → (Fin (m + 1) → ℂ) [⋀^Fin (m + m)]→L[ℝ] ℂ)
open MeasureTheory

example (A : ReflectionCoordinates ρ D)
    (he : ∀ g z, (A.tangentEquiv.symm (τ g z) : E) = ρ g (A.tangentEquiv.symm z : E))
    (hT : ∀ g z, T z = (T (ρ g z)).compContinuousLinearMap ((ρ g).restrictScalars ℝ))
    {S : Set V} (hs : MeasurableSet S) (g : H) :
    (∫ p in τ g '' S, T (A.tangentEquiv.symm p : E)
      (fun i ↦ (A.tangentEquiv.symm (complexFrame m i) : E))) =
    ∫ p in S, T (A.tangentEquiv.symm p : E)
      (fun i ↦ (A.tangentEquiv.symm (complexFrame m i) : E)) :=
  setIntegral_image_contRepresentation_eq τ g hs fun p _ ↦
    tangentForm_eq_abs_det_smul ρ τ A.tangentEquiv T he hT g p

assert_no_sorry tangentForm_eq_abs_det_smul

end LeanGeometry.Kahler
