module

import LeanGeometry.Geometry.Submanifold.CurvatureEstimate
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenSignedFinite

open LeanGeometry.Ilmanen1995

open Function MeasureTheory Set
open scoped ENNReal ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [T2Space M] [BorelSpace M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [FiniteDimensional ℝ E]

example
    {y : E} {R : ℝ} (F : M → Metric.ball y R) (hProper : IsProperMap F)
    (hF : ContMDiff IP 𝓘(ℝ, E) 3 (fun x ↦ (F x : E)))
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun z ↦ (F z : E)) x))
    (hR : 1 < R) :
    let X : M → E := fun x ↦ (F x : E)
    let μ := materialImmersionArea X hF
    let B := X ⁻¹' Metric.ball y 1
    let B' := X ⁻¹' Metric.ball y R
    let g₂ := materialTwiceCappedGenus 2 (univ : Set M)
    let D := materialImmersionAnnularAreaRatio X μ y R
    (∫⁻ x in B', ENNReal.ofReal (‖materialImmersionMeanCurvature X x‖ ^ 2) ∂μ) ≠ ⊤ →
    g₂ ≠ ⊤ → D ≠ ⊤ →
    (-2) * (∫ x in B, materialImmersionSecondFundamentalSq X x ∂μ) ≤
      (∫ x in B', ‖materialImmersionMeanCurvature X x‖ ^ 2 ∂μ) +
      8 * Real.pi * ((g₂.toNat : ℝ) / 2) -
      8 * Real.pi * (ConnectedComponents.mk '' B).ncard +
      24 * Real.pi * D.toReal * R ^ 2 / (3 * (R - 1) ^ 2) := by
  intro X μ B B' g₂ D hH hG hD
  have h := theorem3_sharp_real_Icc F hProper hF hImm hR
    (by norm_num : (0:ℝ) < 3) le_rfl hH hG hD
  rw [show (1:ℝ) - 3 = -2 by norm_num] at h
  exact h

assert_no_sorry theorem3_sharp_real_Icc

end LeanGeometryTests.IlmanenSignedFinite
