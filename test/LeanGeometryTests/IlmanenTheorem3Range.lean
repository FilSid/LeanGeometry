module

import LeanGeometry.Geometry.Submanifold.CurvatureEstimate
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.NormNum

namespace LeanGeometryTests.IlmanenTheorem3Range

open LeanGeometry.Ilmanen1995
open Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [T2Space M] [BorelSpace M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [FiniteDimensional ℝ E]

-- Recover the full signed coefficient at the endpoint.
example
    {y : E} {R : ℝ} (F : M → Metric.ball y R) (hProper : IsProperMap F)
    (hF : ContMDiff IP 𝓘(ℝ, E) 3 (fun x ↦ (F x : E)))
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun z ↦ (F z : E)) x))
    (hR : 1 < R) :
    let X : M → E := fun x ↦ (F x : E)
    let μ := materialImmersionArea X hF
    let B := X ⁻¹' Metric.ball y 1
    let B' := X ⁻¹' Metric.ball y R
    (((-2) * (∫ x in B, materialImmersionSecondFundamentalSq X x ∂μ) : ℝ) : EReal) ≤
      ((∫⁻ x in B', ENNReal.ofReal (‖materialImmersionMeanCurvature X x‖ ^ 2) ∂μ) : EReal) +
      ((4 * Real.pi : ℝ) : EReal) * (ENat.toENNReal (materialTwiceCappedGenus 2 (univ : Set M)) : EReal) +
      ((24 * Real.pi * R ^ 2 / (3 * (R - 1) ^ 2) : ℝ) : EReal) *
        (materialImmersionAnnularAreaRatio X μ y R : EReal) -
      ((8 * Real.pi * (ConnectedComponents.mk '' B).ncard : ℝ) : EReal) := by
  simpa only [show (1:ℝ) - 3 = -2 by norm_num] using
    theorem3_sharp_signed_Icc F hProper hF hImm hR (by norm_num : (0:ℝ) < 3) le_rfl

-- Use the uniform statement on an arbitrary individual immersion.
example
    {y : E} {R ε : ℝ} (F : M → Metric.ball y R) (hProper : IsProperMap F)
    (hF : ContMDiff IP 𝓘(ℝ, E) 3 (fun x ↦ (F x : E)))
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun z ↦ (F z : E)) x))
    (hR : 1 < R) (hε : 0 < ε) (hε₃ : ε ≤ 3) :
    let X : M → E := fun x ↦ (F x : E)
    let μ := materialImmersionArea X hF
    let B := X ⁻¹' Metric.ball y 1
    let B' := X ⁻¹' Metric.ball y R
    ENNReal.ofReal (1 - ε) *
        (∫⁻ x in B, ENNReal.ofReal (materialImmersionSecondFundamentalSq X x) ∂μ) +
      ENNReal.ofReal (8 * Real.pi * (ConnectedComponents.mk '' B).ncard) ≤
      (∫⁻ x in B', ENNReal.ofReal (‖materialImmersionMeanCurvature X x‖ ^ 2) ∂μ) +
      ENNReal.ofReal (4 * Real.pi) * ENat.toENNReal (materialTwiceCappedGenus 2 (univ : Set M)) +
      ENNReal.ofReal (24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2)) *
        materialImmersionAnnularAreaRatio X μ y R :=
  (theorem3_range_iff_Icc hε).2 hε₃ F hProper hF hImm hR

example {ε : ℝ} (hε : 3 < ε) :
    ∃ R > (1:ℝ), ¬ (ε * (R - 1)^2 ≤ 3 * R^2) := by
  obtain ⟨R,hR,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ :=
    (FlatDisk.AtRadius.theorem3_sharp_counterexamples hε).exists
  exact ⟨R,hR,mt (FlatDisk.AtRadius.rearranged_iff hR (lt_trans (by norm_num) hε)).2 h⟩

assert_no_sorry theorem3_sharp_Icc
assert_no_sorry theorem3_sharp_signed_Icc
assert_no_sorry theorem3_range_iff_Icc

end LeanGeometryTests.IlmanenTheorem3Range
