module

public import LeanGeometry.Ilmanen1995.ProperAnnularRadius
public import LeanGeometry.Ilmanen1995.RadialMeanCurvatureBound
public import LeanGeometry.Ilmanen1995.ParabolicAreaGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Pointwise quadratic curvature budget for a smooth proper slice -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Function Set MeasureTheory
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- At unit remaining time the full material curvature energy is bounded
by the actual local shrinker defect and a quadratic area contribution.
The genus parameter `G` bounds twice the capped genus. Only the centered
area growth is used. The annular estimate comes from the regular ball
cuts of the given immersion. -/
public theorem curvatureEnergyMeasure_ball_le_unit_defect_add_quadratic
    (S : ProperImmersedSurfaceSlice M E)
    (hSmooth : ContMDiff IP 𝓘(ℝ, E) ∞ S.position)
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    {C : ℝ} (hC : 0 ≤ C)
    (hArea : ∀ r > 0, surfaceVarifoldMass S.varifold (Metric.ball 0 r) ≤
      ENNReal.ofReal (C*r^2)) {R : ℝ} (hR : 0 < R) :
    S.curvatureEnergyMeasure (Metric.ball 0 R) ≤
      ENNReal.ofReal ((4*Real.pi*(G:ℝ)+96*C) + (18*C)*R^2 + S.defectEnergy 1 (3*R)) := by
  let : Nonempty M := ⟨S.inverse 0 0⟩
  have hChart (j : ℕ) : ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target := by
    have h := (hSmooth.comp_contMDiffOn (S.chartSmooth j)).contDiffOn
    exact (h.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)).congr
      (fun _ hz ↦ congrArg S.position (S.inverse_eq j hz))
  have hSpatial := S.annular_curvatureEstimate_radius 0 (n := ∞) (by simp)
    hChart hSmooth hG hR
  change (∫ x in S.position ⁻¹' Metric.ball 0 R, S.secondFundamentalSq x ∂S.area) ≤
    S.meanCurvatureEnergy (2*R) + 4*Real.pi*(G:ℝ) +
      24*R⁻¹^2 * S.area.real (S.preimageBall (2*R)) at hSpatial
  have hV (r : ℝ) (hr : 0 < r) : S.area.real (S.preimageBall r) ≤ C*r^2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hArea r hr)
    rw [S.surfaceVarifoldMass_eq, Measure.map_apply S.proper.continuous.measurable
      measurableSet_ball, ENNReal.toReal_ofReal (mul_nonneg hC (sq_nonneg _))] at h
    exact h
  have hAnn : 24*R⁻¹^2 * S.area.real (S.preimageBall (2*R)) ≤ 96*C := by
    calc
      _ ≤ 24*R⁻¹^2 * (C*(2*R)^2) := mul_le_mul_of_nonneg_left (hV _ (by positivity)) (by positivity)
      _ = 96*C := by field_simp; ring
  have hRadial := S.meanCurvatureEnergy_le_defectEnergy_add_area (s := 1) zero_lt_one hR
  rw [div_one] at hRadial
  let := S.isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  have hFinite : S.curvatureEnergyMeasure (Metric.ball 0 R) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0 : E) R).measure_lt_top.ne
      (measure_mono Metric.ball_subset_closedBall)
  rw [← ENNReal.ofReal_toReal hFinite]
  apply ENNReal.ofReal_le_ofReal
  rw [← measureReal_def, S.curvatureEnergyMeasure_real_ball]
  linarith only [hSpatial, hAnn, hRadial, hV (3*R) (by positivity)]

/-- Recenter and rescale the original smooth proper immersion. The bound
uses the same material genus and area constant at every positive scale. -/
public theorem curvatureEnergyMeasure_ball_le_radial_defect_add_quadratic
    (S : ProperImmersedSurfaceSlice M E) (y : E) {a R C : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hC : 0 ≤ C)
    (hArea : ∀ x : E, ∀ r > 0, (S.area.map S.position) (Metric.ball x r) ≤
      ENNReal.ofReal (C*r^2))
    (hSmooth : ContMDiff IP 𝓘(ℝ, E) ∞ S.position)
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞)) :
    (S.parabolicZoom y ha).curvatureEnergyMeasure (Metric.ball 0 R) ≤
      ENNReal.ofReal ((4*Real.pi*(G:ℝ)+96*C) + (18*C)*R^2 +
        (S.parabolicZoom y ha).defectEnergy 1 (3*R)) := by
  have hZoom : ContDiff ℝ ∞ (fun z : E ↦ a⁻¹ • (z-y)) :=
    (contDiff_id.sub contDiff_const).const_smul _
  exact (S.parabolicZoom y ha).curvatureEnergyMeasure_ball_le_unit_defect_add_quadratic
    (hZoom.contMDiff.comp hSmooth) hG hC
    (fun r _ ↦ S.surfaceVarifoldMass_parabolicZoom_ball_le_of_quadratic_bound y ha hArea 0 r) hR

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
