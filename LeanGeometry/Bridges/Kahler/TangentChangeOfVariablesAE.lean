module

public import LeanGeometry.Bridges.Kahler.FiniteLinearIntegral

/-! # Change of variables up to a null set in the target -/

public section
namespace LeanGeometry.Kahler

open MeasureTheory Set

variable {m : ℕ}
local notation "V" => (Fin m → ℂ)

/-- The target may differ from the image by a null set. The derivative
can be singular on the source piece. -/
theorem integrableOn_and_setIntegral_eq_of_ae_image
    {A : V → V} {A' : V → V →L[ℝ] V} {S W : Set V} {f g : V → ℂ}
    (hs : MeasurableSet S) (ha : ∀ p ∈ S, HasFDerivAt A (A' p) p)
    (hi : InjOn A S) (hw : A '' S =ᵐ[volume] W)
    (he : ∀ p ∈ S, f p = |(A' p).det| • g (A p)) (hf : IntegrableOn f S) :
    IntegrableOn g W ∧ (∫ y in W, g y) = ∫ p in S, f p := by
  refine ⟨(integrableOn_congr_set_ae hw).mp ?_,
    (setIntegral_congr_set hw.symm).trans (setIntegral_image_eq_of_abs_det_smul hs ha hi he)⟩
  apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
    (fun p hp ↦ (ha p hp).hasFDerivWithinAt) hi g).mpr
  exact hf.congr_fun (fun p hp ↦ he p hp) hs

end LeanGeometry.Kahler
