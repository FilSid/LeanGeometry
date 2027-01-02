module

public import LeanGeometry.Ilmanen1995.SharpComponentSum
public import LeanGeometry.Ilmanen1995.RelativeSharpDensity
import LeanGeometry.Ilmanen1995.EmptyMaterialSurface
import Mathlib.Tactic.Positivity

/-! # The largest uniform parameter interval for Ilmanen's Theorem 3

For the positive curvature coefficient, use the annular absorption
estimate. For the remaining range, apply the sharp mass and curvature
bound separately to every whole component meeting the inner ball.
The area ratio is taken over the printed interval [1,R].
-/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [T2Space M] [BorelSpace M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [FiniteDimensional ℝ E]

/-- Equation (10) with the curvature coefficient truncated at zero.
This strengthens the signed estimate when ε exceeds one. Infinite
energy, genus and area ratio are permitted on the right. -/
public theorem theorem3_sharp_Icc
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
        materialImmersionAnnularAreaRatio X μ y R := by
  rcases le_total ε 1 with hle | hle
  · exact correctedLocalCurvatureEstimate_of_smoothImmersion_Icc F hProper hF hImm hR hε hle
  dsimp only
  let X : M → E := fun x ↦ (F x : E)
  change ContMDiff IP 𝓘(ℝ, E) 3 X at hF
  change ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) X x) at hImm
  cases isEmpty_or_nonempty M with
  | inl h =>
    have hμ : materialImmersionArea X hF = 0 := Measure.eq_zero_of_isEmpty _
    change _ ≤ _ + _ + _ * materialImmersionAnnularAreaRatio X (materialImmersionArea X hF) y R
    simp [hμ, X, materialImmersionAnnularAreaRatio, componentImage_ncard_of_isEmpty,
      materialTwiceCappedGenus_of_isEmpty]
  | inr h =>
    obtain ⟨S,hpos,hArea,hH,hA⟩ := exists_relativeSlice_of_smoothImmersion F hProper hF hImm
    have hEstimate := S.localCurvatureEstimate_of_component_lower_Icc hR hle hε₃
      (S.sharp_density_le_component hR)
    have hRatio : S.annularAreaRatio =
        materialImmersionAnnularAreaRatio X (materialImmersionArea X hF) y R := by
      change materialImmersionAnnularAreaRatio S.position S.area y R = _
      rw [hArea, hpos]
    rw [hH, hA, hRatio, hArea, hpos] at hEstimate
    exact hEstimate

end LeanGeometry.Ilmanen1995
