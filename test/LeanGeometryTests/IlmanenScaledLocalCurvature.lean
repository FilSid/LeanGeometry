module

import LeanGeometry.Ilmanen1995.ScaledLocalCurvature
import Mathlib.Util.AssertNoSorry

/-! # The spatial estimate used in Ilmanen (1995), Theorem 4 -/

namespace LeanGeometryTests.IlmanenScaledLocalCurvature

open Function MeasureTheory Set LeanGeometry.Ilmanen1995
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

-- The only area information comes from the given slice at radii in [r, 2r].
-- The ambient space needs no chosen measurable structure, and M may be empty.
example {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ℝ × M → E) {I : Set ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ))
    {s : ℝ} (hs : s ∈ I)
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : IsProperMap (fun x ↦ F (s, x)))
    (y : E) {r D ε : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hArea : ∀ R ∈ Icc r (2 * r), smoothFlowArea F hF s ((fun x ↦ F (s, x)) ⁻¹' Metric.ball y R) ≤
      ENNReal.ofReal (gaussianBallGrowthConstant * D * R ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞)) :
    ENNReal.ofReal (1 - ε) * smoothFlowBallLIntegral F hF y r s ≤
      (∫⁻ x in (fun w ↦ F (s, w)) ⁻¹' Metric.ball y (2 * r),
        ENNReal.ofReal (‖materialImmersionMeanCurvature (fun w ↦ F (s, w)) x‖ ^ 2)
          ∂smoothFlowArea F hF s) +
        ENNReal.ofReal (4 * Real.pi * G + 96 * gaussianBallGrowthConstant * D / ε) :=
  scaled_local_curvature_of_smoothFlowArea F hF hs hImm hProper y hr hD hε hε₁ hArea hG

assert_no_sorry LeanGeometry.Ilmanen1995.scaled_local_curvature_of_smoothFlowArea

end LeanGeometryTests.IlmanenScaledLocalCurvature
