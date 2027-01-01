module

public import LeanGeometry.Bridges.Kahler.FiniteLinearIntegral
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! # Changes of complex linear coordinates on measurable pieces -/

public section
namespace LeanGeometry.Kahler

open MeasureTheory

variable {m : ℕ}
local notation "V" => (Fin m → ℂ)

/-- The absolute real Jacobian identifies the two densities on a measurable
piece. Integrability in either coordinate system suffices for the other. -/
theorem integrableOn_image_iff_and_setIntegral_eq (A : V ≃L[ℂ] V)
    {S : Set V} {f g : V → ℂ} (hs : MeasurableSet S)
    (he : ∀ p ∈ S, f p = |(A.toContinuousLinearMap.restrictScalars ℝ).det| • g (A p)) :
    (IntegrableOn g (A '' S) ↔ IntegrableOn f S) ∧
      (∫ y in A '' S, g y) = ∫ x in S, f x := by
  let L := A.toContinuousLinearMap.restrictScalars ℝ
  have hA (p : V) : HasFDerivAt A L p := L.hasFDerivAt
  refine ⟨?_, setIntegral_image_eq_of_abs_det_smul (A' := fun _ ↦ L) hs
    (fun p _ ↦ hA p) A.injective.injOn he⟩
  refine (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (f' := fun _ ↦ L) hs
    (fun p _ ↦ (hA p).hasFDerivWithinAt) A.injective.injOn g).trans ?_
  exact integrableOn_congr_fun (fun p hp ↦ (he p hp).symm) hs

end LeanGeometry.Kahler
