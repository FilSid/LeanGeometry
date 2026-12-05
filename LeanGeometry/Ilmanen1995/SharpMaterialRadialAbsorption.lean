module

public import LeanGeometry.Ilmanen1995.RegularBallBoundaryMajorant
public import LeanGeometry.Ilmanen1995.WeightedSliceCurvature
public import LeanGeometry.Ilmanen1995.RadialKernelExteriorCoarea
import Mathlib.Tactic.Linarith

/-! # Sharp annular absorption with the native material coarea kernel -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S : ProperImmersedSurfaceSlice M E} {y : E}

private theorem integrableOn_ball (S : ProperImmersedSurfaceSlice M E) (y : E)
    {f : M → ℝ} (hf : Continuous f) (R : ℝ) :
    IntegrableOn f (S.position ⁻¹' Metric.ball y R) S.area := by
  let _ := S.area_compact_finite
  have hC := S.proper.isCompact_preimage (isCompact_closedBall y R)
  exact (hf.continuousOn.integrableOn_compact' hC hC.isClosed.measurableSet).mono_set
    (preimage_mono Metric.ball_subset_closedBall)

set_option maxHeartbeats 550000 in
/-- A single coarea kernel on the actual Gram area controls all annular
radii at once. In particular the boundary curvature majorant is integrable
on almost every regular spherical leaf, without a separate boundary
integrability assumption. -/
public theorem RadialCoareaKernel.ae_integrable_radialCurvatureMajorant
    (K : S.RadialCoareaKernel y 1) {R : ℝ} :
    ∀ᵐ u ∂(volume.restrict (Ioo (1 : ℝ) R)),
      Integrable (S.radialCurvatureMajorant y K.gradient) (K.exteriorSlice u) := by
  let ρ (x : M) := ‖S.position x-y‖
  let κ := S.radialCurvatureMajorant y K.gradient
  let J := Ioo (1 : ℝ) R
  let W := (ρ ⁻¹' J).indicator (fun x ↦ ENNReal.ofReal (κ x))
  have hρ : Measurable ρ := (S.proper.continuous.sub continuous_const).norm.measurable
  have hκ := S.measurable_radialCurvatureMajorant y K.continuous_gradient
  have hW : Measurable W := hκ.ennreal_ofReal.indicator (hρ measurableSet_Ioo)
  obtain ⟨hM,hCoarea⟩ := K.exteriorSlice_coarea W hW
  let B (x : M) := Real.sqrt (S.secondFundamentalSq x) + (max 1 (ρ x))⁻¹
  have hBpos (x : M) : 0 ≤ B x :=
    add_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (zero_le_one.trans (le_max_left _ _)))
  have hB : Continuous B :=
    S.continuous_secondFundamentalSq.sqrt.add
      ((continuous_const.max (S.proper.continuous.sub continuous_const).norm).inv₀
        (fun x ↦ (zero_lt_one.trans_le (le_max_left (1 : ℝ) (ρ x))).ne'))
  have hIntB := S.integrableOn_ball y hB R
  have hRhoBall : ρ ⁻¹' Iio R = S.position ⁻¹' Metric.ball y R := by ext x; simp [ρ,Metric.mem_ball,dist_eq_norm]
  rw [← hRhoBall] at hIntB
  have hFinite : (∫⁻ u : ℝ, ∫⁻ x, W x ∂K.exteriorSlice u) ≠ (⊤ : ℝ≥0∞) := by
    rw [← hCoarea]
    apply ne_top_of_le_ne_top (b := ∫⁻ x in ρ ⁻¹' Iio R, ENNReal.ofReal (B x) ∂S.area)
    · rw [← ofReal_integral_eq_lintegral_ofReal hIntB (Eventually.of_forall hBpos)]
      exact ENNReal.ofReal_ne_top
    rw [← lintegral_indicator (hρ measurableSet_Iio)]
    apply lintegral_mono
    intro x
    change W x * K.exteriorJacobian x ≤ (ρ ⁻¹' Iio R).indicator (fun x ↦ ENNReal.ofReal (B x)) x
    by_cases hx : ρ x ∈ J
    · have hxR : x ∈ ρ ⁻¹' Iio R := hx.2
      have hj : K.exteriorJacobian x = ENNReal.ofReal ‖K.gradient x‖ :=
        indicator_of_mem (show x ∈ ρ ⁻¹' Ioi 1 from hx.1) _
      rw [show W x = _ from indicator_of_mem (show x ∈ ρ ⁻¹' J from hx) _,indicator_of_mem hxR,hj]
      simpa only [B,max_eq_right hx.1.le] using S.ofReal_radialCurvatureMajorant_mul_gradient_le y K.gradient x
    · rw [show W x = 0 from indicator_of_notMem (show x ∉ ρ ⁻¹' J from hx) _,zero_mul]
      exact zero_le
  have hFin := ae_restrict_of_ae (s := J) (ae_lt_top hM hFinite)
  filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet J from measurableSet_Ioo),hFin] with u hu hU
  have hLeaf : ∀ᵐ x ∂K.exteriorSlice u, ρ x = u := by
    have hSet : MeasurableSet (ρ ⁻¹' {u}) := hρ (measurableSet_singleton u)
    rw [← K.exteriorSlice_support u]
    exact ae_restrict_mem hSet
  have hEq : (∫⁻ x, ENNReal.ofReal (κ x) ∂K.exteriorSlice u) = ∫⁻ x, W x ∂K.exteriorSlice u := by
    apply lintegral_congr_ae
    filter_upwards [hLeaf] with x hxu
    have hxJ : x ∈ ρ ⁻¹' J := by change ρ x ∈ J; rwa [hxu]
    exact (indicator_of_mem hxJ (fun x ↦ ENNReal.ofReal (κ x))).symm
  refine ⟨hκ.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall (S.radialCurvatureMajorant_nonneg y K.gradient))).mpr ?_⟩
  rwa [hEq]

set_option maxHeartbeats 700000 in
/-- Sharp annular absorption on a proper immersed material surface, from
the regular-cut estimates on the very same radial coarea kernel. The
input is the remaining one-leaf curvature estimate with its signed
topological term. All radial coarea, cutoff, and integrability statements
are derived using the original induced material area. -/
public theorem sharp_localCurvatureEstimate_of_ae_curvature_bound
    (K : S.RadialCoareaKernel y 1) {R D ε g₀ c₀ : ℝ}
    (hR : 1 < R) (hD : 0 ≤ D) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hArea : ∀ s : ℝ, 0 < s → s ≤ R →
      S.area (S.position ⁻¹' Metric.ball y s) ≤ ENNReal.ofReal (Real.pi * D * s ^ 2))
    (hCut : ∀ᵐ u ∂(volume.restrict (Ioo (1 : ℝ) R)),
      (∫ x in S.position ⁻¹' Metric.closedBall y u, S.secondFundamentalSq x ∂S.area) ≤
        (∫ x in S.position ⁻¹' Metric.closedBall y u, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
          (8 * Real.pi * g₀ - 8 * Real.pi * c₀) +
            4 * ∫ x, S.radialCurvatureMajorant y K.gradient x ∂K.exteriorSlice u) :
    (1 - ε) * (∫ x in S.position ⁻¹' Metric.ball y 1, S.secondFundamentalSq x ∂S.area) ≤
      (∫ x in S.position ⁻¹' Metric.ball y R, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
        (8 * Real.pi * g₀ - 8 * Real.pi * c₀) + 24 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2) := by
  let ρ (x : M) := ‖S.position x-y‖
  let κ := S.radialCurvatureMajorant y K.gradient
  let a (x : M) := Real.sqrt (S.secondFundamentalSq x)
  let g := K.exteriorJacobian
  have hρ : Measurable ρ := (S.proper.continuous.sub continuous_const).norm.measurable
  have ha : Measurable a := S.continuous_secondFundamentalSq.sqrt.measurable
  have hκ := S.measurable_radialCurvatureMajorant y K.continuous_gradient
  have hg : Measurable g := K.measurable_exteriorJacobian
  have haSq (x : M) : (a x)^2 = S.secondFundamentalSq x := Real.sq_sqrt (S.secondFundamentalSq_nonneg x)
  have hRhoBall (r : ℝ) : ρ ⁻¹' Iio r = S.position ⁻¹' Metric.ball y r := by
    ext x
    simp [ρ,Metric.mem_ball,dist_eq_norm]
  have hRhoClosed (r : ℝ) : {x | ρ x ≤ r} = S.position ⁻¹' Metric.closedBall y r := by
    ext x
    simp [ρ,Metric.mem_closedBall,dist_eq_norm]
  have hArea' (s : ℝ) (hs₀ : 0 < s) (hsR : s ≤ R) :
      S.area {x | ρ x < s} ≤ ENNReal.ofReal (Real.pi * D * s^2) := by
    change S.area (ρ ⁻¹' Iio s) ≤ _
    rw [hRhoBall]
    exact hArea s hs₀ hsR
  have hA := S.integrableOn_ball y S.continuous_secondFundamentalSq R
  rw [← hRhoBall] at hA
  have hA' : IntegrableOn (fun x ↦ (a x)^2) (ρ ⁻¹' Iio R) S.area := by simpa only [haSq] using hA
  have hH := S.integrableOn_ball y (S.continuous_meanCurvature.norm.pow 2) R
  rw [← hRhoBall] at hH
  have hMass : S.area (ρ ⁻¹' Iio R) ≠ (⊤ : ℝ≥0∞) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hArea' R (zero_lt_one.trans hR) le_rfl)
  have hFb : ∀ᵐ u ∂volume, ∀ᵐ x ∂K.exteriorSlice u, ρ x ∈ Ioo 1 R →
      ENNReal.ofReal (κ x) * g x ≤ ENNReal.ofReal (a x + (ρ x)⁻¹) :=
    Eventually.of_forall fun _ ↦ Eventually.of_forall fun x hx ↦ by
      have hj : g x = ENNReal.ofReal ‖K.gradient x‖ :=
        indicator_of_mem (show x ∈ ρ ⁻¹' Ioi 1 from hx.1) _
      rw [hj]
      exact S.ofReal_radialCurvatureMajorant_mul_gradient_le y K.gradient x
  have hCut' : ∀ᵐ u ∂(volume.restrict (Ioo (1 : ℝ) R)),
      (∫ x in {x | ρ x ≤ u}, (a x)^2 ∂S.area) ≤
        (∫ x in {x | ρ x ≤ u}, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
          (8 * Real.pi * g₀ - 8 * Real.pi * c₀) + 4 * ∫ x, κ x ∂K.exteriorSlice u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,hCut] with u hu hCutU
    rw [hRhoClosed]
    simpa only [haSq] using hCutU
  have hW := integral_weighted_curvature_le_of_regular_cuts
    S.area K.exteriorSlice ρ a (fun x ↦ ‖S.meanCurvature x‖) κ hρ ha hκ
    (fun x ↦ Real.sqrt_nonneg _) (S.radialCurvatureMajorant_nonneg y K.gradient) g hg
    hR hMass hA' hH K.exteriorSlice_support K.exteriorSlice_coarea hFb
    (K.ae_integrable_radialCurvatureMajorant (R := R)) hCut'
  have h := integral_curvature_le_of_radial_absorption S.area ρ a (fun x ↦ ‖S.meanCurvature x‖)
    hρ ha (fun _ ↦ Real.sqrt_nonneg _) hR hD hε hε₁ hArea' hA' hH hW
  simpa only [haSq,hRhoBall] using h

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
