module

import LeanGeometry.Compat.Rectifiable.Surface

open LeanGeometry.Ilmanen1995 MeasureTheory Set TauCeti

local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "G" => ℤ × R2

-- This group has no half of (1,0), hence no real vector space structure.
example : ¬ ∃ w : G, w + w = (1, 0) := by
  rintro ⟨w, hw⟩
  have h : w.1 + w.1 = 1 := congrArg Prod.fst hw
  omega

example :
    let i : R2 → G := fun x ↦ (0, x)
    0 < μHE[2] (i '' univ) ∧ CountablyRectifiable 2 (i '' univ) := by
  intro i
  have hi : Isometry i := by
    intro x y
    simp [i, Prod.edist_eq]
  refine ⟨?_, (CountablyRectifiable.euclidean univ).image hi.lipschitzWith.lipschitzOnWith⟩
  rw [hi.euclideanHausdorffMeasure_image, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact isOpen_univ.measure_pos volume univ_nonempty
