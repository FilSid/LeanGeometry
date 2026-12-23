module

public import LeanGeometry.Ilmanen1995.IntegralSurfaceVarifold
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

/-! # Two-dimensional rectifiability

The surface development uses patches in the product plane with the sup norm.
Tau Ceti uses patches in the Euclidean plane. A bi-Lipschitz change of parameters
preserves the images, so the exceptional set in the ambient space stays the same.
-/

namespace LeanGeometry.Compat

open LeanGeometry.Ilmanen1995 MeasureTheory Set TauCeti

/-- The two Lipschitz cover definitions agree without any measurability
or local finiteness assumption on the set. -/
public theorem isCountablySurfaceRectifiable_iff {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    (A : Set E) :
    IsCountablySurfaceRectifiable A ↔ CountablyRectifiable 2 A := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod])).toContinuousLinearEquiv
  constructor
  · rintro ⟨ι, hι, D, f, K, hf, hnull⟩
    have hPlane := (CountablyRectifiable.euclidean (univ : Set (EuclideanSpace ℝ (Fin 2)))).image
      e.toContinuousLinearMap.lipschitzWith.lipschitzOnWith
    have hD (i : ι) : CountablyRectifiable 2 (D i) := by
      apply hPlane.mono
      rw [image_univ]
      exact fun y _ ↦ e.surjective y
    exact (CountablyRectifiable.iUnion (fun i ↦ (hD i).image (hf i))).mono_ae
      (ae_subset.mpr hnull)
  · intro h
    obtain ⟨D, f, hf, ha⟩ := countablyRectifiable_iff.mp h
    choose K hK using hf
    -- Only the values on D i matter. No Lipschitz extension to the whole
    -- parameter plane or linear structure on the target is needed.
    let F (i : ℕ) := Function.extend Subtype.val (f i) (fun _ ↦ 0)
    have hext (i : ℕ) : (D i).domRestrict (F i) = f i :=
      funext fun x ↦ Subtype.val_injective.extend_apply (f i) (fun _ ↦ 0) x
    have hF (i : ℕ) : LipschitzOnWith (K i) (F i) (D i) := by
      rw [lipschitzOnWith_iff_restrict, hext]
      exact hK i
    refine ⟨ℕ, inferInstance, fun i ↦ e.symm ⁻¹' D i, fun i ↦ F i ∘ e.symm, _,
      fun i ↦ (hF i).comp e.symm.toContinuousLinearMap.lipschitzWith.lipschitzOnWith
        (mapsTo_preimage _ _), ?_⟩
    have himage (i : ℕ) : (F i ∘ e.symm) '' (e.symm ⁻¹' D i) = range (f i) := by
      rw [image_comp, image_preimage_eq _ e.symm.surjective, ← range_domRestrict, hext]
    simpa only [himage] using ha

end LeanGeometry.Compat
