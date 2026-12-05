module

public import LeanGeometry.Ilmanen1995.CoareaDensity
import Mathlib.Tactic.Positivity

/-! # Length density under centering and positive dilation -/

namespace LeanGeometry.Ilmanen1995

open Set MeasureTheory
open scoped ContDiff ENNReal

local notation "Plane" => ℝ × ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Undo the positive dilation in the induced one-dimensional coarea density. -/
public theorem scaled_coareaSliceDensity (F : Plane → E) (V : Set Plane)
    (hV : IsOpen V) (hF : ContDiffOn ℝ 1 F V) {R : ℝ} (hR : 0 < R) (y : E) (z : Plane) :
    ENNReal.ofReal R * coareaSliceDensity (fun w ↦ R⁻¹ • (F w - y)) V z =
      coareaSliceDensity F V z := by
  by_cases hz : z ∈ V
  · have hDif := (hF.contDiffAt (hV.mem_nhds hz)).differentiableAt one_ne_zero
    rw [coareaSliceDensity, coareaSliceDensity, indicator_of_mem hz, indicator_of_mem hz,
      fderiv_fun_const_smul (hDif.sub_const y), fderiv_sub_const]
    simp only [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    rw [← ENNReal.ofReal_mul hR.le, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  · simp only [coareaSliceDensity, indicator_of_notMem hz, mul_zero]

end LeanGeometry.Ilmanen1995
