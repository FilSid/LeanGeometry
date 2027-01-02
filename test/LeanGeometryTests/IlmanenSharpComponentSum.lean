module

import LeanGeometry.Ilmanen1995.SharpComponentSum
import LeanGeometry.Ilmanen1995.RelativeSharpDensity
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenSharpComponentSum

open LeanGeometry.Ilmanen1995

open Function MeasureTheory Set
open scoped ENNReal ContDiff Manifold

open LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {y : E} {R : ℝ} (S : RelativeImmersedSurfaceSlice M E y R)

local notation "IP" => 𝓘(ℝ, Plane)

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]

example {ε : ℝ} (hR : 1 < R) (hε : 0 < ε) (hε₃ : ε ≤ 3)
    (hSmooth : ContMDiff IP 𝓘(ℝ, E) 2 S.position) :
    let B := S.position ⁻¹' Metric.ball y 1
    let B' := S.position ⁻¹' Metric.ball y R
    ENNReal.ofReal (1 - ε) * (∫⁻ x in B, ENNReal.ofReal (S.secondFundamentalSq x) ∂S.area) +
      ENNReal.ofReal (8 * Real.pi * (ConnectedComponents.mk '' B).ncard) ≤
      (∫⁻ x in B', ENNReal.ofReal (‖S.meanCurvature x‖ ^ 2) ∂S.area) +
      ENNReal.ofReal (4 * Real.pi) * ENat.toENNReal (materialTwiceCappedGenus 2 (univ : Set M)) +
      ENNReal.ofReal (24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2)) * S.annularAreaRatio := by
  let : IsManifold IP 2 M := IsManifold.of_le (n := ∞) (by simp)
  rcases le_total ε 1 with h|h
  · exact S.correctedLocalCurvatureEstimate_extended_Icc hR hε h hSmooth
  · exact S.localCurvatureEstimate_of_component_lower_Icc hR h hε₃
      (S.sharp_density_le_component hR)

example (hR : 1 < R) :
    ENNReal.ofReal (8 * Real.pi * (ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)).ncard) ≤
      (∫⁻ x, ENNReal.ofReal (‖S.meanCurvature x‖ ^ 2) ∂S.area) +
      ENNReal.ofReal (24 * Real.pi * R ^ 2 / (3 * (R - 1) ^ 2)) * S.annularAreaRatio := by
  have h := S.components_le_of_component_lower_Icc hR (ε := 3) (by norm_num) le_rfl
    (S.sharp_density_le_component hR)
  have he : S.position ⁻¹' Metric.ball y R = univ := eq_univ_of_forall fun x ↦ (S.immersion x).property
  simpa only [he,setLIntegral_univ] using h

assert_no_sorry components_le_of_component_lower_Icc
assert_no_sorry localCurvatureEstimate_of_component_lower_Icc

end LeanGeometryTests.IlmanenSharpComponentSum
