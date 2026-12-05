module

public import LeanGeometry.Huisken1990.FirstVariation

/-! Translation invariance of the closed first variation. -/

open MeasureTheory
open scoped InnerProductSpace

namespace LeanGeometry.Huisken1990

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
variable {P : Type*} [MeasurableSpace P]

/-- Translating the immersion preserves its closed first variation, with the
same material density, curvature, and normal frame. -/
public theorem HasClosedFirstVariation.translate {μ : Measure P} {F : P → E}
    {J H : P → ℝ} {frame : P → OrthonormalBasis (Fin (n + 1)) ℝ E}
    (h : HasClosedFirstVariation μ F J H frame) (y : E) :
    HasClosedFirstVariation μ (fun p ↦ F p - y) J H frame := by
  intro Y hY
  let Y' : E → E := fun x ↦ Y (x - y)
  have hY' : ContDiff ℝ 1 Y' := hY.comp (contDiff_id.sub contDiff_const)
  have hd (x : E) : fderiv ℝ Y' x = fderiv ℝ Y (x - y) := by
    have hy := (hY.differentiable (by norm_num) (x - y)).hasFDerivAt
    have hx := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const y
    simpa [Y', Function.comp_def] using (hy.comp x hx).fderiv
  have hv := h Y' hY'
  simpa only [HasClosedFirstVariation, tangentialDivergence, hd, Y'] using hv

end LeanGeometry.Huisken1990
