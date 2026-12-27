module

public import LeanGeometry.Ilmanen1995.RelativeCurvatureExhaustion
public import LeanGeometry.Ilmanen1995.RelativeCutIntrinsicRegularity
public import LeanGeometry.Ilmanen1995.RelativeCutCurvatureIntegrals
public import LeanGeometry.Ilmanen1995.CompactSurfaceGenus
public import LeanGeometry.Ilmanen1995.RelativeExtendedCurvature
import LeanGeometry.Ilmanen1995.ProperLocalCurvatureEstimate
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The corrected local curvature estimate on the original material ball -/

namespace LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {y : E} {R : ℝ} (S : RelativeImmersedSurfaceSlice M E y R)

omit [T2Space M] [SecondCountableTopology M] [BorelSpace M] in
/-- The actual original material components counted by the correction in
equation (10) form a finite set. -/
public theorem finite_components_meeting_innerBall (hR : 1 < R) :
    (ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)).Finite := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  have hK := S.isCompact_preimage_closedBall hR
  have hFinite := isCompact_iff_finite.mp (hK.image ConnectedComponents.continuous_coe)
  exact hFinite.subset (image_mono (preimage_mono Metric.ball_subset_closedBall))

set_option maxHeartbeats 1200000 in
/-- Ilmanen’s estimate with `0 < ε ≤ 1` and area control on `(0,R]` for the immersion
proper into its open ambient ball, in the finite-energy case. Each smaller
outer ball uses one physical coarea kernel for the regular cuts, and its
estimate is transferred through literal equality of the original measures
and curvature energies before exhaustion. -/
public theorem correctedLocalCurvatureEstimate [IsManifold IP 2 M]
    {D ε : ℝ} {G : ℕ} (hR : 1 < R) (hD : 0 ≤ D) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hImmersionSmooth : ContMDiff IP 𝓘(ℝ, E) 2 S.position)
    (hGenus : materialTwiceCappedGenus 2 (univ : Set M) ≤ (G : ℕ∞))
    (hArea : ∀ s : ℝ, 0 < s → s ≤ R → S.area (S.position ⁻¹' Metric.ball y s) ≤
      ENNReal.ofReal (Real.pi * D * s ^ 2))
    (hH : IntegrableOn (fun x ↦ ‖S.meanCurvature x‖ ^ 2) (S.position ⁻¹' Metric.ball y R) S.area) :
    (1 - ε) * (∫ x in S.position ⁻¹' Metric.ball y 1, S.secondFundamentalSq x ∂S.area) ≤
      (∫ x in S.position ⁻¹' Metric.ball y R, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
      8 * Real.pi * ((G : ℝ) / 2) -
      8 * Real.pi * (ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)).ncard +
      24 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2) := by
  have hSq : ContDiff ℝ 2 (fun x : E ↦ ‖x-y‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hρ : ContMDiff IP IR 2 (fun x ↦ ‖S.position x-y‖ ^ 2) :=
    hSq.contMDiff.comp hImmersionSmooth
  apply S.curvatureEstimate_of_innerExhaustion hR hε hH
  intro s hs hsR
  let a := (s + R) / 2
  have hsa : s < a := by dsimp [a]; linarith
  have haR : a < R := by dsimp [a]; linarith
  have h1a := hs.trans hsa
  have ha : 0 ≤ a := (zero_lt_one.trans h1a).le
  let : Nonempty M := ⟨S.inverse 0 (0,0)⟩
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Plane M
  obtain ⟨T,hT,hCharts,hInverse,hSmooth⟩ := S.exists_properCutGraphSlice ha haR
  have hρT : ContMDiff IP IR 2 (fun x ↦ ‖T.position x-orthogonalInclusion y‖ ^ 2) := by
    rw [hT]
    exact S.contMDiff_graph_sqRadius a (zero_lt_one.trans hR) hρ
  have hAreaT (v : ℝ) (hv : 0 < v) (hvs : v ≤ s) :
      T.area (T.position ⁻¹' Metric.ball (orthogonalInclusion y) v) ≤
        ENNReal.ofReal (Real.pi * D * v ^ 2) := by
    rw [(S.cutGraph_openBall_area_curvature_integrals_eq T hT hCharts hInverse ha
      (hvs.trans_lt hsa)).1]
    exact hArea v hv (hvs.trans hsR.le)
  have hIntInner := S.cutGraph_openBall_area_curvature_integrals_eq T hT hCharts hInverse ha h1a
  have hIntOuter := S.cutGraph_openBall_area_curvature_integrals_eq T hT hCharts hInverse ha hsa
  have h := (T.sharp_localCurvatureEstimate (orthogonalInclusion y) (n := 2)
    (by decide) hs hD hε hε₁ hAreaT hSmooth hρT hGenus)
  have hBall := (S.cutGraph_preimages_eq T hT ha h1a.le).1
  rw [hIntInner.2.1,hIntOuter.2.2.1,hBall] at h
  linarith


/-- Version of (10) with `0 < ε ≤ 1` and radii in `(0,R]` for an immersion proper in the
open Euclidean outer ball. The actual centered area ratio and curvature
energies may be infinite. The finite component correction is written
on the left to express subtraction without ambiguity in this case. -/
public theorem correctedLocalCurvatureEstimate_extended [IsManifold IP 2 M]
    {ε : ℝ} (hR : 1 < R) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hImmersionSmooth : ContMDiff IP 𝓘(ℝ, E) 2 S.position) :
    let B := S.position ⁻¹' Metric.ball y 1
    let B' := S.position ⁻¹' Metric.ball y R
    ENNReal.ofReal (1 - ε) * (∫⁻ x in B, ENNReal.ofReal (S.secondFundamentalSq x) ∂S.area) +
      ENNReal.ofReal (8 * Real.pi * (ConnectedComponents.mk '' B).ncard) ≤
      (∫⁻ x in B', ENNReal.ofReal (‖S.meanCurvature x‖ ^ 2) ∂S.area) +
      ENNReal.ofReal (4 * Real.pi) * ENat.toENNReal (materialTwiceCappedGenus 2 (univ : Set M)) +
      ENNReal.ofReal (24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2)) * S.radialAreaRatio := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Plane M
  apply S.curvatureEstimate_extended_of_finiteEstimate hR hε hε₁
  intro D hD hArea G hGenus hH
  have h := S.correctedLocalCurvatureEstimate hR hD hε hε₁ hImmersionSmooth hGenus hArea hH
  linarith only [h]

end LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice
