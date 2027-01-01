module

import LeanGeometry.MeanCurvatureFlow.IntegralCurvature
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.NormNum

/-! # Theorem 4 from (6), with both temporal endpoints and both parameter regimes -/

namespace LeanGeometryTests.IlmanenTheorem4LocalEstimate

open LeanGeometry.Ilmanen1995
open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]

example
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    {D : ℝ} (hD : 0 ≤ D)
    (hSix : ∀ center : E, ∀ q > 0,
      (∫⁻ z in Metric.ball center q, (Nat.card ↥((fun x ↦ F (0, x)) ⁻¹' {z}) : ℝ≥0∞) ∂μHE[2]) ≤
        ENNReal.ofReal (D * Real.pi * q ^ 2))
    (y : E) {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (ht : t ≤ T) :
    let g2 : ℕ∞ := materialTwiceCappedGenus ∞ (univ : Set M)
    let A := smoothFlowBallEnergy F hF y r
    let L := smoothFlowBallLIntegral F hF y r
    let energyENNReal : ℝ≥0∞ := (ENNReal.ofReal (r ^ 2))⁻¹ * ∫⁻ s in Ico (t - r ^ 2) t, L s
    (∀ ε : ℝ, 0 < ε →
      ((1 - ε : ℝ) : EReal) * (energyENNReal : EReal) ≤
        ((4 * Real.pi : ℝ) : EReal) * ((g2 : ℝ≥0∞) : EReal) +
          ((integralCurvatureConstant * D / ε : ℝ) : EReal)) ∧
    (g2 ≠ ⊤ →
      let g : ℝ := (g2.toNat : ℝ) / 2
      let energy : ℝ := (r ^ 2)⁻¹ * (∫ s in (t - r ^ 2)..t, A s)
      IntervalIntegrable A volume (t - r ^ 2) t ∧
        energyENNReal = ENNReal.ofReal energy ∧
        ∀ ε > 0, (1 - ε) * energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D / ε) :=
  theorem4_integral_curvature_via_local_estimate
    F hF hImm hProper hFlow hD hSix y hr hTime ht

-- The interval starts at zero and runs up to the possibly singular time.
example
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    {D : ℝ} (hD : 0 ≤ D)
    (hSix : ∀ center : E, ∀ q > 0,
      (∫⁻ z in Metric.ball center q, (Nat.card ↥((fun x ↦ F (0, x)) ⁻¹' {z}) : ℝ≥0∞) ∂μHE[2]) ≤
        ENNReal.ofReal (D * Real.pi * q ^ 2))
    (y : E) {r : ℝ} (hr : 0 < r) (hT : T = r ^ 2)
    (hg : materialTwiceCappedGenus ∞ (univ : Set M) ≠ ⊤) :
    let g := ((materialTwiceCappedGenus ∞ (univ : Set M)).toNat : ℝ) / 2
    let A := smoothFlowBallEnergy F hF y r
    let energy := (r ^ 2)⁻¹ * (∫ s in (0 : ℝ)..T, A s)
    IntervalIntegrable A volume 0 T ∧
      (1 - 1 / 2) * energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D / (1 / 2) ∧
      (1 - 2) * energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D / 2 := by
  have h₀ : T - r ^ 2 = 0 := sub_eq_zero.mpr hT
  obtain ⟨hi, _, hAll⟩ := (theorem4_integral_curvature_via_local_estimate
    F hF hImm hProper hFlow hD hSix y hr h₀.ge le_rfl).2 hg
  rw [h₀] at hi hAll
  exact ⟨hi, hAll (1 / 2) (by norm_num), hAll 2 (by norm_num)⟩

assert_no_sorry LeanGeometry.Ilmanen1995.theorem4_integral_curvature_via_local_estimate

end LeanGeometryTests.IlmanenTheorem4LocalEstimate
