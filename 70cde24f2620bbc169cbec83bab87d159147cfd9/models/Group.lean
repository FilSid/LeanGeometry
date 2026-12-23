module

import LeanGeometry.Compat.Rectifiable.Surface

open LeanGeometry.Compat LeanGeometry.Ilmanen1995 MeasureTheory Set TauCeti

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

example (A : Set E) :
    IsCountablySurfaceRectifiable A ↔ CountablyRectifiable 2 A :=
  isCountablySurfaceRectifiable_iff A

example (A : Set E) (h : IsCountablySurfaceRectifiable A) : CountablyRectifiable 2 A :=
  (isCountablySurfaceRectifiable_iff A).mp h

example (A : Set E) (h : CountablyRectifiable 2 A) : IsCountablySurfaceRectifiable A :=
  (isCountablySurfaceRectifiable_iff A).mpr h

local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "G" => ℤ × R2

example :
    let i : R2 → G := fun x ↦ (0, x)
    0 < μHE[2] (i '' univ) ∧ IsCountablySurfaceRectifiable (i '' univ) := by
  intro i
  have hi : Isometry i := by
    intro x y
    simp [i, Prod.edist_eq]
  refine ⟨?_, (isCountablySurfaceRectifiable_iff _).mpr
    ((CountablyRectifiable.euclidean univ).image hi.lipschitzWith.lipschitzOnWith)⟩
  rw [hi.euclideanHausdorffMeasure_image, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact isOpen_univ.measure_pos volume univ_nonempty

#check @isCountablySurfaceRectifiable_iff
#print axioms LeanGeometry.Compat.isCountablySurfaceRectifiable_iff
