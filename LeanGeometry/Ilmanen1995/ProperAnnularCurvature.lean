module

public import LeanGeometry.Ilmanen1995.ProperAnnularKernel
import Mathlib.Tactic.Linarith

/-! # A full-coefficient curvature estimate for time slices -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open MeasureTheory Set
open scoped ContDiff ENNReal Manifold

universe u

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

/-- For the cylinder estimate, absorb only on the open transition annulus.
The unit ball keeps its full curvature energy. The area error is exactly
24 times the mass of the open double ball. Properness makes the complete
double-ball calculation finite, including for noncompact material. -/
public theorem annular_curvatureEstimate
    {M : Type u} {E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) {n : ℕ∞ω} (hn : n ≠ 0)
    [IsManifold IP n M]
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    (hρ : ContMDiff IP IR n (fun x ↦ ‖S.position x-y‖ ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus n (univ : Set M) ≤ (G : ℕ∞)) :
    (∫ x in S.position ⁻¹' Metric.ball y 1, S.secondFundamentalSq x ∂S.area) ≤
      (∫ x in S.position ⁻¹' Metric.ball y 2, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
        4 * Real.pi * (G : ℝ) + 24 * S.area.real (S.position ⁻¹' Metric.ball y 2) := by
  obtain ⟨K⟩ := S.exists_radialCoareaKernel (y := y) (R := 1) zero_lt_one
  have hCut := K.ae_regularBall_curvature_upper_bound (R := 2) hn hSmooth hρ hG
  obtain ⟨hMass, hA, hH, hW⟩ := K.weighted_curvatureEstimate one_lt_two hCut
  let ρ (x : M) := ‖S.position x-y‖
  let a (x : M) := Real.sqrt (S.secondFundamentalSq x)
  have hρm : Measurable ρ := (S.proper.continuous.sub continuous_const).norm.measurable
  have ha : Measurable a := S.continuous_secondFundamentalSq.sqrt.measurable
  have h := integral_curvature_le_of_annular_absorption S.area ρ a (fun x ↦ ‖S.meanCurvature x‖)
    hρm ha (fun _ ↦ Real.sqrt_nonneg _) one_lt_two le_rfl hMass hA hH hW
  have haSq (x : M) : (a x)^2 = S.secondFundamentalSq x := Real.sq_sqrt (S.secondFundamentalSq_nonneg x)
  have hBall (r : ℝ) : ρ ⁻¹' Iio r = S.position ⁻¹' Metric.ball y r := by
    ext x
    simp [ρ, Metric.mem_ball, dist_eq_norm]
  rw [show (24 : ℝ) / (2 - 1) ^ 2 = 24 by norm_num] at h
  simp only [haSq, hBall] at h
  have hc : 0 ≤ 8 * Real.pi *
      ((ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)).ncard : ℝ) := by positivity
  change _ ≤ _ + _ + 24 * (S.area (S.position ⁻¹' Metric.ball y 2)).toReal
  linarith only [h, hc]

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
