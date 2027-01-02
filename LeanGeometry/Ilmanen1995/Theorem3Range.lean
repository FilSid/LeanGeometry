module

public import LeanGeometry.Ilmanen1995.SharpTheorem3
public import LeanGeometry.Ilmanen1995.FlatDiskSharp

/-! # The uniform parameter range in (10) -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

/-- Over all surfaces, all outer radii and all finite-dimensional
Euclidean ambient spaces the largest admissible positive parameter is
three. It suffices to test necessity on plane disks in three-space. -/
public theorem theorem3_range_iff_Icc {ε : ℝ} (hε : 0 < ε) :
    (∀ {M E : Type} [TopologicalSpace M] [ChartedSpace Plane M]
      [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [T2Space M] [BorelSpace M] [SecondCountableTopology M] [IsManifold IP ∞ M]
      [FiniteDimensional ℝ E]
      {y : E} {R : ℝ} (F : M → Metric.ball y R) (_hProper : IsProperMap F)
      (hF : ContMDiff IP 𝓘(ℝ, E) 3 (fun x ↦ (F x : E)))
      (_hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun z ↦ (F z : E)) x)), 1 < R →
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
          materialImmersionAnnularAreaRatio X μ y R) ↔ ε ≤ 3 := by
  constructor
  · intro h
    by_contra! hgt
    obtain ⟨R,hR,_,hp,hs,hi,_,_,_,_,_,_,_,_,_,_,_,hfail⟩ :=
      (FlatDisk.AtRadius.theorem3_sharp_counterexamples hgt).exists
    exact hfail (h (FlatDisk.AtRadius.disk R) hp hs hi hR)
  · intro he M E _ _ _ _ _ _ _ _ _ _ y R F hp hs hi hR
    exact theorem3_sharp_Icc F hp hs hi hR hε he

end LeanGeometry.Ilmanen1995
