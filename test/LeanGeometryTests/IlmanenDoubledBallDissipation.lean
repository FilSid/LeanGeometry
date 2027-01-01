module

import LeanGeometry.Ilmanen1995.DoubledBallDissipation
import Mathlib.Util.AssertNoSorry

/-! # Doubled spatial ball, original time window, and fixed center in (8) -/

namespace LeanGeometryTests.IlmanenDoubledBallDissipation

open Function MeasureTheory Set LeanGeometry.Ilmanen1995
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

example {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (ht : t ≤ T) :
    (∫⁻ s in Ico (t-r^2) t, ∫⁻ x in (fun w ↦ F (s,w)) ⁻¹' Metric.ball y (2*r),
      ENNReal.ofReal (‖materialImmersionMeanCurvature (fun w ↦ F (s,w)) x‖ ^ 2)
        ∂smoothFlowArea F hF s) ≤
      ENNReal.ofReal ((16 * Real.pi * Real.exp 1 + 8 * gaussianBallGrowthConstant) * D * r^2) :=
  doubled_ball_mean_curvature_of_gaussian_defect F hF hImm hProper hFlow y hD hInitial hr hTime ht

assert_no_sorry LeanGeometry.Ilmanen1995.doubled_ball_mean_curvature_of_gaussian_defect

end LeanGeometryTests.IlmanenDoubledBallDissipation
