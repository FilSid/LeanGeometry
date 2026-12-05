module

public import LeanGeometry.Ilmanen1995.RelativeCutGeometry
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

/-! # Exhaustion of the original Euclidean material cuts -/

namespace LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {y : E} {R : ℝ} (S : RelativeImmersedSurfaceSlice M E y R)

omit [BorelSpace M] in
/-- Let inner cutoff radii approach the open outer ball. All energies and
the component term are taken on the original material surface. -/
public theorem curvatureEstimate_of_innerExhaustion {D ε g : ℝ}
    (hR : 1 < R) (hε : 0 < ε)
    (hH : IntegrableOn (fun x ↦ ‖S.meanCurvature x‖ ^ 2) (S.position ⁻¹' Metric.ball y R) S.area)
    (hSmall : ∀ s : ℝ, 1 < s → s < R →
      (1 - ε) * (∫ x in S.position ⁻¹' Metric.ball y 1, S.secondFundamentalSq x ∂S.area) ≤
        (∫ x in S.position ⁻¹' Metric.ball y s, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
        8 * Real.pi * g -
        8 * Real.pi * (ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)).ncard +
        24 * Real.pi * D * s ^ 2 / (ε * (s - 1) ^ 2)) :
    (1 - ε) * (∫ x in S.position ⁻¹' Metric.ball y 1, S.secondFundamentalSq x ∂S.area) ≤
      (∫ x in S.position ⁻¹' Metric.ball y R, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
      8 * Real.pi * g -
      8 * Real.pi * (ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)).ncard +
      24 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2) := by
  let B := (∫ x in S.position ⁻¹' Metric.ball y R, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
    8 * Real.pi * g - 8 * Real.pi * (ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)).ncard
  let err (s : ℝ) := 24 * Real.pi * D * s ^ 2 / (ε * (s - 1) ^ 2)
  have hErr : ContinuousAt err R :=
    (continuousAt_const.mul (continuousAt_id.pow 2)).div
      (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).pow 2))
      (mul_ne_zero hε.ne' (pow_ne_zero _ (sub_pos.mpr hR).ne'))
  have hLim : Tendsto (fun s ↦ B + err s) (𝓝[Ioo 1 R] R) (𝓝 (B + err R)) :=
    (continuousAt_const.add hErr).continuousWithinAt
  let _ : NeBot (𝓝[Ioo 1 R] R) := right_nhdsWithin_Ioo_neBot hR
  apply ge_of_tendsto hLim
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hMono : (∫ x in S.position ⁻¹' Metric.ball y s, ‖S.meanCurvature x‖ ^ 2 ∂S.area) ≤
      (∫ x in S.position ⁻¹' Metric.ball y R, ‖S.meanCurvature x‖ ^ 2 ∂S.area) :=
    setIntegral_mono_set hH (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (preimage_mono (Metric.ball_subset_ball hs.2.le)))
  have h := hSmall s hs.1 hs.2
  dsimp only [B,err]
  linarith

end LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice
