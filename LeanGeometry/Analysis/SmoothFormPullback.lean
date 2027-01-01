module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity

/-! # Smooth pullbacks of differential forms on open sets -/

namespace LeanGeometry

open scoped ContDiff

/-- A smooth map on an open set pulls back a form smooth at the points
of its image to a smooth form on that open set. -/
public theorem contDiffOn_formPullback {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ} {U : Set E}
    {F : E → Y} {R : Y → Y [⋀^Fin k]→L[ℝ] ℂ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hR : ∀ y ∈ F '' U, ContDiffAt ℝ ∞ R y) :
    ContDiffOn ℝ ∞ (fun z ↦ (R (F z)).compContinuousLinearMap (fderiv ℝ F z)) U := by
  intro z hz
  have hd : ContDiffAt ℝ (∞ + 1) F z := (hF.contDiffAt (hU.mem_nhds hz)).of_le (by simp)
  exact (hd.differentialForm_pullback (hR _ ⟨z, hz, rfl⟩)).contDiffWithinAt

end LeanGeometry
