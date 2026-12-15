module

import all LeanGeometry.Ilmanen1995.SlicewiseGaussianVariation
import all LeanGeometry.Ilmanen1995.WeakShrinkerRadialMonotonicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Full Gaussian flux on one proper slice

Pass to the limit in compactly supported variations. Finiteness of the
particle loss will be obtained from a balance in time. -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem twice_gaussian_loss (z v : E) {τ : ℝ} (hτ : 0 < τ) :
    ‖v + (2*τ)⁻¹ • z‖ ^ 2 + ‖v‖ ^ 2 + ‖z‖ ^ 2 / (4*τ^2) =
      2 * gaussianParticleLoss τ z v := by
  unfold gaussianParticleLoss
  rw [norm_add_sq_real,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2*τ)⁻¹),
    real_inner_smul_right,real_inner_comm v z]
  field_simp
  ring

private theorem residual_gaussian_loss (z v p : E) {τ : ℝ} (hτ : 0 < τ)
    (hP : ⟪z,p⟫_ℝ = ‖p‖^2) (hv : ⟪v,p⟫_ℝ = 0) :
    ‖v + (2*τ)⁻¹ • (z-p)‖ ^ 2 =
      gaussianParticleLoss τ z v + ⟪v,z⟫_ℝ / (2*τ) - ‖p‖ ^ 2 / (4*τ^2) := by
  unfold gaussianParticleLoss
  rw [norm_add_sq_real,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2*τ)⁻¹),
    mul_pow,norm_sub_sq_real,hP,real_inner_smul_right,inner_sub_right,hv,real_inner_comm v z]
  field_simp
  ring

private theorem norm_residual_sq_le_gaussian_loss (z v p : E) {τ : ℝ} (hτ : 0 < τ)
    (hP : ⟪z,p⟫_ℝ = ‖p‖^2) (hv : ⟪v,p⟫_ℝ = 0) :
    ‖v + (2*τ)⁻¹ • (z-p)‖ ^ 2 ≤ 2 * gaussianParticleLoss τ z v := by
  have h : ‖v + (2*τ)⁻¹ • (z-p)‖ ^ 2 ≤ ‖v + (2*τ)⁻¹ • z‖ ^ 2 := by
    rw [norm_add_sq_real,norm_add_sq_real,norm_smul,norm_smul,
      real_inner_smul_right,real_inner_smul_right,inner_sub_right,hv,sub_zero]
    refine add_le_add le_rfl (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) _)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_sq_real,hP]
    linarith [sq_nonneg ‖p‖]
  rw [← twice_gaussian_loss _ _ hτ]
  exact h.trans ((le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right
    (by positivity)))

variable [FiniteDimensional ℝ E]

private theorem plane_inner_projection (P : SurfacePlane E) (z : E) :
    ⟪z,P.val z⟫_ℝ = ‖P.val z‖^2 := by
  obtain ⟨L,_,hL⟩ := P.property
  rw [← hL]
  have ho := L.starProjection_inner_eq_zero z (L.starProjection z) (L.starProjection_apply_mem z)
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at ho
  exact sub_eq_zero.mp ho

private noncomputable def gaussianFlux (τ : ℝ) (z v p : E) : ℝ :=
  1/τ + ⟪v,z⟫_ℝ / (2*τ) - ‖p‖ ^ 2 / (4*τ^2)

omit [FiniteDimensional ℝ E] in
private theorem gaussianFlux_eq (z v p : E) {τ : ℝ} (hτ : 0 < τ)
    (hP : ⟪z,p⟫_ℝ = ‖p‖^2) (hv : ⟪v,p⟫_ℝ = 0) :
    gaussianFlux τ z v p = 1/τ + ‖v + (2*τ)⁻¹ • (z-p)‖ ^ 2 -
      gaussianParticleLoss τ z v := by
  rw [residual_gaussian_loss _ _ _ hτ hP hv]
  unfold gaussianFlux
  ring

private theorem radial_flux_eq (q : SurfaceVarifoldPoint E) (H y : E)
    {T s : ℝ} (hs : s < T) (δ : ℝ) :
    let z := q.1-y
    let ρ := backwardGaussian 2 T z s
    let u := radialFactor δ (‖z‖ ^ 2)
    let Y (x : E) := radialGaussianTest δ T s y x • (x-y)
    surfaceVarifoldDivergence Y q + ⟪H,Y q.1⟫_ℝ =
      u^3 * (ρ * gaussianFlux (T-s) z H (q.2.val z)) -
        3 * δ * u^2 * ‖q.2.val z‖^2 * (ρ/(T-s)) := by
  intro z ρ u Y
  have hd := (contDiff_radialGaussianTest δ T s y).differentiable (by norm_num)
  dsimp only [Y]
  rw [surfaceVarifoldDivergence_smul_displacement hd y,radialGaussianTest_derivative,
    real_inner_smul_right, plane_inner_projection]
  dsimp only [gaussianFlux,radialGaussianTest,z,ρ,u]
  have hτ := sub_pos.mpr hs
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
private theorem abs_radial_flux_le (z v p : E) {τ δ ρ : ℝ} (hτ : 0 < τ)
    (hδ : 0 < δ) (hρ : 0 ≤ ρ)
    (hP : ⟪z,p⟫_ℝ = ‖p‖^2) (hv : ⟪v,p⟫_ℝ = 0) :
    let u := radialFactor δ (‖z‖ ^ 2)
    |u^3 * (ρ * gaussianFlux τ z v p) - 3*δ*u^2*‖p‖^2*(ρ/τ)| ≤
      4 * (ρ/τ) + ρ * gaussianParticleLoss τ z v := by
  intro u
  have hP' : ‖p‖^2 ≤ ‖z‖^2 := by
    have h := sq_nonneg ‖z-p‖
    rw [norm_sub_sq_real,hP] at h
    linarith only [h]
  obtain ⟨hu₀,hu₁,_,hm⟩ := radialFactor_bounds hδ (sq_nonneg ‖z‖)
  have hr := norm_residual_sq_le_gaussian_loss z v p hτ hP hv
  have hf : |ρ * gaussianFlux τ z v p| ≤ ρ/τ + ρ * gaussianParticleLoss τ z v := by
    rw [gaussianFlux_eq z v p hτ hP hv]
    rw [show ρ/τ = ρ*(1/τ) by ring]
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [mul_nonneg hρ (one_div_nonneg.mpr hτ.le),
        mul_nonneg hρ (sq_nonneg ‖v + (2*τ)⁻¹ • (z-p)‖)]
    · linarith only [mul_le_mul_of_nonneg_left hr hρ]
  have hb : δ*u^2*‖p‖^2 ≤ 1 := (mul_le_mul_of_nonneg_left hP' (by positivity)).trans hm
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (pow_nonneg hu₀ _),abs_of_nonneg (by positivity :
    0 ≤ 3*δ*u^2*‖p‖^2*(ρ/τ))]
  linarith only [(mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hu₀ hu₁ (n := 3))).trans hf,
    mul_le_mul_of_nonneg_right hb (div_nonneg hρ hτ.le)]

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E]

private theorem integrable_gaussian_flux_zero
    (S : ProperImmersedSurfaceSlice M E) (y : E) {T s : ℝ} (hs : s < T)
    (hB : Integrable (fun x ↦ backwardGaussian 2 T (S.position x-y) s / (T-s)) S.area)
    (hL : Integrable (fun x ↦ backwardGaussian 2 T (S.position x-y) s *
      gaussianParticleLoss (T-s) (S.position x-y) (S.meanCurvature x)) S.area) :
    let g (x : M) := backwardGaussian 2 T (S.position x-y) s *
      gaussianFlux (T-s) (S.position x-y) (S.meanCurvature x) ((S.tangentPlane x).val (S.position x-y))
    Integrable g S.area ∧ (∫ x, g x ∂S.area) = 0 := by
  intro g
  let z (x : M) := S.position x-y
  let p (x : M) := (S.tangentPlane x).val (z x)
  let w (x : M) := backwardGaussian 2 T (z x) s
  let b (x : M) := 4 * (w x / (T-s)) + w x * gaussianParticleLoss (T-s) (z x) (S.meanCurvature x)
  let Y (δ : ℝ) (x : E) := radialGaussianTest δ T s y x • (x-y)
  let f (δ : ℝ) (x : M) := surfaceVarifoldDivergence (Y δ) (S.position x,S.tangentPlane x) +
    ⟪S.meanCurvature x,Y δ (S.position x)⟫_ℝ
  have hi : ∀ᶠ δ in 𝓝[>] (0:ℝ), Integrable (f δ) S.area ∧ (∫ x, f δ x ∂S.area) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact material_integral_flux_zero S (Y δ)
      ((contDiff_radialGaussianTest δ T s y).smul (contDiff_id.sub contDiff_const))
      (hasCompactSupport_radialGaussianField hδ T s y)
  have hb : Integrable b S.area := (hB.const_mul _).add hL
  have hle : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ x, ‖f δ x‖ ≤ b x := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ x
    dsimp only [f,Y]
    rw [Real.norm_eq_abs,radial_flux_eq _ _ _ hs]
    exact abs_radial_flux_le (z x) (S.meanCurvature x) (p x) (sub_pos.mpr hs)
      hδ (backwardGaussian_pos 2 hs _).le (plane_inner_projection _ _)
      (S.inner_meanCurvature_tangentProjection_eq_zero _ _)
  have hlim : ∀ᵐ x ∂S.area, Tendsto (fun δ ↦ f δ x) (𝓝[>] 0) (𝓝 (g x)) := by
    refine Eventually.of_forall fun x ↦ ?_
    have h : Tendsto (fun δ ↦ radialFactor δ (‖z x‖^2)) (𝓝[>] 0) (𝓝 1) := by
      have ht : Continuous (fun δ ↦ radialFactor δ (‖z x‖^2)) := by unfold radialFactor; fun_prop
      simpa [radialFactor] using (ht.tendsto 0).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    have ht := ((h.pow 3).mul_const (g x)).sub
      (((((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).const_mul 3).mul
        (h.pow 2)).mul_const (‖p x‖^2)).mul_const (w x/(T-s)))
    simpa only [f,Y,radial_flux_eq _ _ _ hs,g,z,w,p,one_pow,one_mul,mul_zero,zero_mul,sub_zero,id] using ht
  have hm := hi.mono fun _ h ↦ h.1.aestronglyMeasurable
  have hf (δ : ℝ) : AEStronglyMeasurable (f δ) S.area := by
    have hd : ContDiff ℝ 1 (Y δ) :=
      (contDiff_radialGaussianTest δ T s y).smul (contDiff_id.sub contDiff_const)
    exact (((continuous_surfaceVarifoldDivergence hd).comp
      (S.proper.continuous.prodMk S.continuous_tangentPlane)).add
        (S.continuous_meanCurvature.inner (hd.continuous.comp S.proper.continuous))).aestronglyMeasurable
  refine ⟨hb.mono' (aestronglyMeasurable_of_tendsto_ae _ hf hlim)
    (hlim.mono fun x hx ↦ le_of_tendsto hx.norm (hle.mono fun _ h ↦ h x)),?_⟩
  exact tendsto_nhds_unique (tendsto_integral_filter_of_dominated_convergence b hm
    (hle.mono fun _ h ↦ Eventually.of_forall h) hb hlim)
    (tendsto_const_nhds.congr' (hi.mono fun _ h ↦ h.2.symm))

end LeanGeometry.Ilmanen1995
