module

public import LeanGeometry.Ilmanen1995.SignedShellFlux
public import LeanGeometry.Ilmanen1995.SimultaneousMaterialFlux
import all LeanGeometry.Ilmanen1995.RadialVariationTests
import all LeanGeometry.Ilmanen1995.RadialTestDivergence
import all LeanGeometry.Ilmanen1995.RegularBallSignedCurvature
import all LeanGeometry.Ilmanen1995.CriticalSurfaceDensityEstimate
import all LeanGeometry.Ilmanen1995.SlicewiseGaussianVariation
import Mathlib.Tactic.Ring

/-! # Cutoff variation of a radial field with arbitrary centre -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : ProperImmersedSurfaceSlice M E} {y : E} (K : S.RadialCoareaKernel y 1)
    [BorelSpace M] [T2Space M]

local notation "J" => Ioo (1:ℝ) 2
local notation "rad" => fun x : M ↦ ‖S.position x-y‖
local notation "shell" => (rad) ⁻¹' J
local notation "outer" => S.position ⁻¹' Metric.closedBall y 2

omit [BorelSpace M] [T2Space M] in
private theorem tail_direction {w : ℝ → ℝ} (hw : Continuous w)
    (hs : HasCompactSupport w) (hJ : tsupport w ⊆ J) (x : M) (v : E) :
    fderiv ℝ (fun z : E ↦ testTail w ‖z-y‖) (S.position x) ((S.tangentPlane x).val v) =
      -w ‖S.position x-y‖ * ⟪K.gradient x,v⟫_ℝ := by
  by_cases h : S.position x - y = 0
  · have hx : ‖S.position x-y‖ < 1 := by simp [h]
    have hc : (fun z : E ↦ testTail w ‖z-y‖) =ᶠ[𝓝 (S.position x)] fun _ ↦ testTail w 0 := by
      filter_upwards [((continuous_id.sub continuous_const).norm.continuousAt.eventually
        (gt_mem_nhds hx))] with z hz
      rw [testTail_one (show ‖z-y‖ < 1 from hz).le,testTail_one zero_le_one]
    have hw' : w ‖S.position x-y‖ = 0 :=
      notMem_support.mp fun hv ↦ hx.not_ge (hJ (subset_tsupport w hv)).1.le
    rw [hc.fderiv_eq,hw']
    simp
  let f := fun z : E ↦ z-y
  have hf : DifferentiableAt ℝ f (S.position x) := differentiableAt_id.sub_const y
  have hd := (hasDerivAt_testTail hw hs hJ ‖f (S.position x)‖).comp_hasFDerivAt (S.position x)
    (hf.norm ℝ h).hasFDerivAt
  have hd' : fderiv ℝ (fun z : E ↦ testTail w ‖z-y‖) (S.position x) =
      -w ‖S.position x-y‖ • fderiv ℝ (fun z ↦ ‖f z‖) (S.position x) := hd.fderiv
  rw [hd',_root_.smul_apply,smul_eq_mul,fderiv_norm_comp_apply_eq_inner hf h,
    show fderiv ℝ f (S.position x) = ContinuousLinearMap.id ℝ E from
      ((hasFDerivAt_id _).sub_const y).fderiv,ContinuousLinearMap.id_apply]
  by_cases he : 1 < ‖S.position x-y‖
  · rw [exterior_gradient_projection K he]
    obtain ⟨L,_,hL⟩ := (S.tangentPlane x).property
    rw [← hL,L.inner_starProjection_left_eq_right,real_inner_smul_left]
  have hw0 : w ‖S.position x-y‖ = 0 := notMem_support.mp fun hh ↦ he (hJ (subset_tsupport w hh)).1
  rw [hw0,neg_zero,zero_mul,zero_mul]

omit [BorelSpace M] [T2Space M] in
private theorem shifted_divergence {w : ℝ → ℝ} (hw : Continuous w)
    (hs : HasCompactSupport w) (hJ : tsupport w ⊆ J)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (z : E) (x : M) :
    let Y := fun p ↦ φ p • (p-z)
    let W := fun p ↦ testTail w ‖p-y‖ • Y p
    surfaceVarifoldDivergence W (S.position x,S.tangentPlane x) +
      ⟪S.meanCurvature x,W (S.position x)⟫_ℝ =
    testTail w ‖S.position x-y‖ * (surfaceVarifoldDivergence Y (S.position x,S.tangentPlane x) +
      ⟪S.meanCurvature x,Y (S.position x)⟫_ℝ) -
      w ‖S.position x-y‖ * ⟪K.gradient x,Y (S.position x)⟫_ℝ := by
  dsimp only
  simp only [smul_smul]
  have ht := (radial_test_contDiff hw hs hJ y).differentiable_one
  have hφ' := hφ.differentiable_one
  rw [surfaceVarifoldDivergence_smul_centered (ζ := fun p ↦ testTail w ‖p-y‖ * φ p) (ht.mul hφ') z,
    surfaceVarifoldDivergence_smul_centered hφ' z]
  dsimp only [Pi.mul_apply]
  rw [fderiv_fun_mul (ht _) (hφ' _)]
  simp only [add_apply,_root_.smul_apply,smul_eq_mul,
    real_inner_smul_right,tail_direction K hw hs hJ]
  ring

end ProperImmersedSurfaceSlice
end LeanGeometry.Ilmanen1995
