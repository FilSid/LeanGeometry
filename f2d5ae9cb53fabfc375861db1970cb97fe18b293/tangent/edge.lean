module
import LeanGeometry.GMT.Rectifiable.HalfPlane
import LeanGeometry.GMT.Rectifiable.Density

open LeanGeometry.GMT MeasureTheory Set
open scoped ENNReal

-- Compare the genuine half-weight plane with a geometric half-plane in the *same* dimension.
-- Every aperture captures the latter, yet no positive flat weight works.
example :
    ∃ (P : OpenGA.Grassmannian ℝ 1) (v : ℝ),
      HasDensityAt 1 ((μHE[1] : Measure ℝ).restrict (P.plane : Set ℝ)) 0 1 ∧
      HasFlatTangentAt (ENNReal.ofReal (1/2) • (μHE[1] : Measure ℝ).restrict (P.plane : Set ℝ))
        0 P (1/2) ∧
      HasDensityAt 1 ((μHE[1] : Measure ℝ).restrict (halfPlane P v)) 0 (1/2) ∧
      (∀ ε : ℝ, 0 < ε → {y ∈ halfPlane P v | ε * ‖y‖ < ‖y - P.projection y‖} = ∅) ∧
      ∀ (Q : OpenGA.Grassmannian ℝ 1) (θ : ℝ),
        ¬ HasFlatTangentAt ((μHE[1] : Measure ℝ).restrict (halfPlane P v)) 0 Q θ := by
  let P : OpenGA.Grassmannian ℝ 1 := ⟨⊤, by simp⟩
  have hv : (1 : ℝ) ∈ P.plane := by simp [P, OpenGA.Grassmannian.plane]
  have h := hasUnitTangentAt_plane (P := P) P.plane.zero_mem
  refine ⟨P, 1, h.hasDensityAt, ?_, hasDensityAt_halfPlane hv one_ne_zero,
    fun _ hε ↦ halfPlane_outsideCone_eq_empty P 1 hε,
    fun _ _ ↦ not_hasFlatTangentAt_halfPlane hv one_ne_zero⟩
  simpa only [mul_one] using HasFlatTangentAt.smul h (show (0 : ℝ) < 1/2 by norm_num)
