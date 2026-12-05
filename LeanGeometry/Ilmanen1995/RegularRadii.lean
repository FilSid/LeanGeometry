module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Passing from squared distances to positive radii

Squared distance is smooth at the center. Away from the center its critical
points are those of distance, and a null set of squared values gives a null
set of positive radii.
-/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set

/-- Null exceptional sets for squared radial values give null exceptional sets
for positive radii. The null set need not be measurable. -/
public theorem volume_positive_sq_preimage_eq_zero {S : Set ℝ} (hS : volume S = 0) :
    volume {r : ℝ | 0 < r ∧ r ^ 2 ∈ S} = 0 := by
  have hDiff : DifferentiableOn ℝ Real.sqrt (S ∩ Ioi 0) := by
    intro r hr
    exact (Real.hasDerivAt_sqrt (mem_Ioi.mp hr.2).ne').differentiableAt.differentiableWithinAt
  have hNull : volume (Real.sqrt '' (S ∩ Ioi 0)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hDiff
      (measure_mono_null inter_subset_left hS)
  apply measure_mono_null _ hNull
  rintro r ⟨hr, hsq⟩
  exact ⟨r ^ 2, ⟨hsq, pow_pos hr _⟩, Real.sqrt_sq hr.le⟩

/-- Away from the center, the differential of squared radial distance vanishes
exactly where the differential of radial distance does. -/
public theorem fderiv_norm_sq_eq_zero_iff {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : X → E} {x : X} (hF : DifferentiableAt ℝ F x) (hFx : F x ≠ 0) :
    fderiv ℝ (fun y ↦ ‖F y‖ ^ 2) x = 0 ↔ fderiv ℝ (fun y ↦ ‖F y‖) x = 0 := by
  rw [fderiv_fun_pow 2 (hF.norm ℝ hFx)]
  have hFactor : (2 : ℕ) • ‖F x‖ ^ ((2 : ℕ) - 1) ≠ 0 := by
    simpa only [Nat.reduceSub, pow_one, two_nsmul] using
      (ne_of_gt (add_pos (norm_pos_iff.mpr hFx) (norm_pos_iff.mpr hFx)) :
        ‖F x‖ + ‖F x‖ ≠ 0)
  exact smul_eq_zero_iff_right hFactor

end LeanGeometry.Ilmanen1995
