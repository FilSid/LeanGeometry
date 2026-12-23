module

import LeanGeometry.Compat.Varifold.Plane
import LeanGeometry.GMT.Rectifiable.Density
import LeanGeometry.GMT.Rectifiable.HalfPlane

open LeanGeometry.Compat LeanGeometry.GMT LeanGeometry.GMT.Varifold MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

-- Both densities equal one half in the very same plane and at the very same point.
-- Only the evenly weighted plane has the corresponding flat blow-up.
example (P : OpenGA.Grassmannian E m) {v : E} (hv : v ∈ P.plane) (hne : v ≠ 0) :
    let V := ENNReal.ofReal (1/2) • planeVarifold P
    let ν := (μHE[m] : Measure E).restrict (halfPlane P v)
    HasDensityAt m ν 0 (1/2) ∧
    varifoldLowerDensity m (toPaperLib V) 0 = 1/2 ∧
    HasFlatTangentAt (varifoldWeight m (toPaperLib V)) 0 P (1/2) ∧
    (∀ Q : OpenGA.Grassmannian E m, ∀ θ, ¬ HasFlatTangentAt ν 0 Q θ) ∧
    varifoldWeight m (toPaperLib V) ≠ ν := by
  intro V ν
  have hu := hasUnitTangentAt_plane (P := P) P.plane.zero_mem
  have hw : varifoldWeight m (toPaperLib V) =
      ENNReal.ofReal (1/2) • (μHE[m] : Measure E).restrict (P.plane : Set E) := by
    rw [toPaperLib_weight, ← weight_planeVarifold, weight, weight,
      Measure.map_smul _ measurable_fst.aemeasurable]
  have ht : HasFlatTangentAt (varifoldWeight m (toPaperLib V)) 0 P (1/2) := by
    rw [hw]
    simpa only [mul_one] using HasFlatTangentAt.smul hu (show (0:ℝ) < 1/2 by norm_num)
  have hno (Q : OpenGA.Grassmannian E m) (θ : ℝ) : ¬ HasFlatTangentAt ν 0 Q θ :=
    not_hasFlatTangentAt_halfPlane hv hne
  refine ⟨hasDensityAt_halfPlane hv hne, ?_, ht, hno, fun he ↦ hno P (1/2) (he ▸ ht)⟩
  rw [toPaperLib_lowerDensity, ← toPaperLib_weight, hw]
  have hd := HasUnitTangentAt.hasDensityAt hu
  have h : HasDensityAt m (ENNReal.ofReal (1/2) •
      (μHE[m] : Measure E).restrict (P.plane : Set E)) 0 (ENNReal.ofReal (1/2)) := by
    unfold HasDensityAt massRatio at hd ⊢
    simpa only [smul_apply, smul_eq_mul, div_eq_mul_inv, mul_assoc, mul_one] using
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1/2)) hd (Or.inl one_ne_zero)
  rw [h.lowerDensity_eq]
  norm_num [ENNReal.ofReal_div_of_pos]
