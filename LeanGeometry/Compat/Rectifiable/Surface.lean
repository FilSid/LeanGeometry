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
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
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
    obtain ⟨F, hF, ha⟩ := h.exists_lipschitzWith_cover
    choose K hK using hF
    refine ⟨ℕ, inferInstance, fun _ ↦ univ, fun i ↦ F i ∘ e.symm, _,
      fun i ↦ ((hK i).comp e.symm.toContinuousLinearMap.lipschitzWith).lipschitzOnWith, ?_⟩
    simpa only [image_univ, e.symm.surjective.range_comp] using ha

end LeanGeometry.Compat
