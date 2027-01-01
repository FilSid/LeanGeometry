module

public import LeanGeometry.Bridges.Kahler.TangentChangeOfVariablesAE

/-! # Change of variables on a piece of the target -/

namespace LeanGeometry.Kahler

open MeasureTheory Set

variable {m : ℕ}
local notation "V" => (Fin m → ℂ)

/-- Restrict a change of variables to a measurable part of the target when
the image of the original source agrees with the target almost everywhere. -/
public theorem integrableOn_and_setIntegral_eq_of_subset_ae_image
    {A : V → V} {A' : V → V →L[ℝ] V} {S W : Set V} {f g : V → ℂ}
    (hs : MeasurableSet S) (ha : ∀ p ∈ S, HasFDerivAt A (A' p) p)
    (hi : InjOn A S) (hw : A '' S =ᵐ[volume] W)
    (he : ∀ p ∈ S, f p = |(A' p).det| • g (A p)) (hf : IntegrableOn f S)
    {T : Set V} (ht : MeasurableSet T) (hsub : T ⊆ W) :
    MeasurableSet (S ∩ A ⁻¹' T) ∧ IntegrableOn g T ∧
      (∫ y in T, g y) = ∫ p in S ∩ A ⁻¹' T, f p := by
  have hm : MeasurableSet (S ∩ A ⁻¹' T) := by
    have hc : ContinuousOn A S := fun p hp ↦ (ha p hp).continuousAt.continuousWithinAt
    have h : MeasurableSet ((Subtype.val : S → V) ⁻¹' (A ⁻¹' T)) :=
      (continuousOn_iff_continuous_domRestrict.mp hc).measurable ht
    simpa only [image_preimage_eq_inter_range, Subtype.range_val, inter_comm] using
      (MeasurableEmbedding.subtype_coe hs).measurableSet_image' h
  refine ⟨hm, integrableOn_and_setIntegral_eq_of_ae_image hm (fun p hp ↦ ha p hp.1)
    (hi.mono inter_subset_left) ?_ (fun p hp ↦ he p hp.1) (hf.mono_set inter_subset_left)⟩
  rw [image_inter_preimage]
  exact (ae_eq_set_inter hw .rfl).trans (by rw [inter_eq_self_of_subset_right hsub])

end LeanGeometry.Kahler
