module

import LeanGeometry.Ilmanen1995.FlowFiberGaussian
import Mathlib.Util.AssertNoSorry

/-! # Single-slice area density and comparison at an earlier flow time -/

namespace LeanGeometryTests.IlmanenFlowFiberGaussian

open Filter Function MeasureTheory Set LeanGeometry.Ilmanen1995
open scoped ContDiff ENNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

example (F : ℝ × M → E) {I : Set ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ)) {s : ℝ} (hs : s ∈ I)
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : IsProperMap (fun x ↦ F (s,x))) (y : E) :
    Tendsto (fun r : ℝ ↦ ((smoothFlowArea F hF s).map (fun x ↦ F (s,x))).real
      (Metric.ball y r) / (Real.pi * r^2)) (𝓝[>] 0)
      (𝓝 (Nat.card ↥((fun x ↦ F (s,x)) ⁻¹' {y}) : ℝ)) :=
  tendsto_normalized_smoothFlowArea_ball F hF hs hImm hProper y

example [Nonempty M] (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < T) (y : E) :
    (Nat.card ↥((fun x ↦ F (b,x)) ⁻¹' {y}) : ℝ) ≤
      surfaceGaussianMass ((smoothFlowArea F hF a).map (fun x ↦ F (a,x))) y b a :=
  fiber_card_le_surfaceGaussianMass F hF hImm hProper hFlow hD hInitial ha hab hb y

assert_no_sorry LeanGeometry.Ilmanen1995.tendsto_normalized_smoothFlowArea_ball
assert_no_sorry LeanGeometry.Ilmanen1995.fiber_card_le_surfaceGaussianMass

end LeanGeometryTests.IlmanenFlowFiberGaussian
