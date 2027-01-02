module

import LeanGeometry.Ilmanen1995.CurvatureParameterAverage
import Mathlib.Util.AssertNoSorry

/-! # The finite curvature average and the full range of parameters -/

namespace LeanGeometryTests.IlmanenCurvatureParameterAverage

open MeasureTheory Set LeanGeometry.Ilmanen1995
open scoped ENNReal

example (L P : ℝ → ℝ≥0∞)
    {t r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (G : ℕ)
    (hSlice : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s ∈ Ico (t - r ^ 2) t,
      ENNReal.ofReal (1 - ε) * L s ≤ P s +
        ENNReal.ofReal (4 * Real.pi * (G : ℝ) + 96 * gaussianBallGrowthConstant * D / ε))
    (hMean : (∫⁻ s in Ico (t - r ^ 2) t, P s) ≤
      ENNReal.ofReal ((16 * Real.pi * Real.exp 1 + 8 * gaussianBallGrowthConstant) * D * r ^ 2)) :
    let e := (ENNReal.ofReal (r ^ 2))⁻¹ * ∫⁻ s in Ico (t - r ^ 2) t, L s
    e < ⊤ ∧ ∀ ε : ℝ, 0 < ε →
      (1 - ε) * e.toReal ≤ 4 * Real.pi * (G : ℝ) + integralCurvatureConstant * D / ε :=
  curvature_average_of_parameter_estimate L P hr hD G hSlice hMean

assert_no_sorry LeanGeometry.Ilmanen1995.curvature_average_of_parameter_estimate

end LeanGeometryTests.IlmanenCurvatureParameterAverage
