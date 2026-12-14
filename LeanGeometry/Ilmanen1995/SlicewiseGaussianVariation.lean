module

import LeanGeometry.Ilmanen1995.MaterialMeanCurvatureNormality
import all LeanGeometry.Ilmanen1995.WeakShrinkerRadialMonotonicity
import all LeanGeometry.Ilmanen1995.LocalGaussianCutoff
import all LeanGeometry.Ilmanen1995.ParticleGaussianDissipation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The normalization term on a proper immersed surface

The logarithmic loss of the unnormalized Gaussian times the material
area density is nonnegative on each particle. Its Gaussian average on
a proper slice bounds the derivative of the two-dimensional Gaussian
normalization. The compact test uses one slice at a time.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def gaussianParticleLoss (τ : ℝ) (z v : E) : ℝ :=
  ⟪z,v⟫_ℝ / (2 * τ) + ‖z‖ ^ 2 / (4 * τ ^ 2) + ‖v‖ ^ 2

private theorem gaussianParticleLoss_nonneg {τ : ℝ} (hτ : 0 < τ) (z v : E) :
    0 ≤ gaussianParticleLoss τ z v := by
  unfold gaussianParticleLoss
  linarith only [particle_gaussian_velocity_bound z v hτ, sq_nonneg ‖v‖]

private noncomputable def radialFactor (δ d : ℝ) := max 0 (1 - δ * d)

private noncomputable def radialTrace (δ d : ℝ) :=
  radialFactor δ d ^ 3 - 3 * δ * radialFactor δ d ^ 2 * d

private theorem radialFactor_bounds {δ d : ℝ} (hδ : 0 < δ) (hd : 0 ≤ d) :
    0 ≤ radialFactor δ d ∧ radialFactor δ d ≤ 1 ∧ 0 ≤ δ * radialFactor δ d ^ 2 * d ∧
      δ * radialFactor δ d ^ 2 * d ≤ 1 := by
  have h₁ : radialFactor δ d ≤ 1 :=
    max_le zero_le_one (sub_le_self _ (mul_nonneg hδ.le hd))
  have h₀ : 0 ≤ radialFactor δ d := le_max_left _ _
  refine ⟨h₀,h₁,by positivity,?_⟩
  rcases le_total (δ * d) 1 with h | h
  · rw [mul_right_comm]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ h₀ h₁)).trans h
  · simp [radialFactor, max_eq_left (sub_nonpos.mpr h)]

private theorem abs_radialTrace_le {δ d : ℝ} (hδ : 0 < δ) (hd : 0 ≤ d) :
    |radialTrace δ d| ≤ 4 := by
  obtain ⟨h₀,h₁,hl,hu⟩ := radialFactor_bounds hδ hd
  unfold radialTrace
  exact abs_le.mpr ⟨by linarith only [hu,pow_nonneg h₀ 3],
    by linarith only [hl,pow_le_one₀ h₀ h₁ (n := 3)]⟩

private noncomputable def radialGaussianTest (δ T s : ℝ) (y x : E) : ℝ :=
  (2 * (T - s))⁻¹ * (radialFactor δ (‖x-y‖ ^ 2) ^ 3 * backwardGaussian 2 T (x-y) s)

private theorem contDiff_radialGaussianTest (δ T s : ℝ) (y : E) :
    ContDiff ℝ 1 (radialGaussianTest δ T s y) := by
  have h : ContDiff ℝ 1 (fun x : E ↦ x-y) := contDiff_id.sub contDiff_const
  have hQ : ContDiff ℝ 1 (fun x : E ↦ 1 - δ * ‖x-y‖ ^ 2) :=
    contDiff_const.sub (contDiff_const.mul (h.norm_sq ℝ))
  have hφ := (contDiff_posPart_pow (n := 3) (by decide)).comp hQ
  have hw : ContDiff ℝ 1 (fun x : E ↦ backwardGaussian 2 T (x-y) s) := by
    unfold backwardGaussian
    exact contDiff_const.mul ((h.norm_sq ℝ).neg.div_const _).exp
  exact contDiff_const.mul (hφ.mul hw)

private theorem radialGaussianTest_derivative (δ T s : ℝ) (y x v : E) :
    let z := x-y
    let u := radialFactor δ (‖z‖ ^ 2)
    let ρ := backwardGaussian 2 T z s
    fderiv ℝ (radialGaussianTest δ T s y) x v =
      (2 * (T - s))⁻¹ * (u ^ 3 * (-ρ / (2 * (T-s))) - 6 * δ * u ^ 2 * ρ) * ⟪z,v⟫_ℝ := by
  intro z u ρ
  let Q (a : E) := ‖a-y‖ ^ 2
  have hQ : HasFDerivAt Q ((2 : ℝ) • innerSL ℝ z) x := by
    convert ((hasFDerivAt_id x).sub_const y).norm_sq using 1 <;> simp [Q, z, id_eq, two_smul]
  have hφ := (hasDerivAt_posPart_pow (n := 3) (by decide) (1 - δ * Q x)).comp_hasFDerivAt x
    ((hQ.const_mul δ).const_sub 1)
  have hw := (hasFDerivAt_backwardGaussian_space 2 T s z).comp x
    ((hasFDerivAt_id x).sub_const y)
  have hd := ((hφ.mul hw).const_mul (2 * (T-s))⁻¹).fderiv
  change fderiv ℝ (radialGaussianTest δ T s y) x = _ at hd
  rw [hd]
  simp only [add_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply,
    Function.comp_apply, id_eq, neg_apply]
  norm_num [u,ρ,radialFactor,Q,z]
  ring

private theorem normal_square_bound (z v p : E) {τ : ℝ} (hτ : 0 < τ)
    (hP : ⟪z,p⟫_ℝ = ‖p‖^2) (hv : ⟪v,p⟫_ℝ = 0) :
    0 ≤ gaussianParticleLoss τ z v + ⟪v,z⟫_ℝ / (2*τ) - ‖p‖ ^ 2 / (4*τ^2) := by
  have h := sq_nonneg ‖(2*τ) • v + (z-p)‖
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*τ),
    norm_sub_sq_real, real_inner_smul_left, inner_sub_right, hP, hv] at h
  unfold gaussianParticleLoss
  rw [real_inner_comm v z]
  field_simp
  linarith only [h]

private theorem radialTrace_bound (z v p : E) {τ δ ρ : ℝ} (hτ : 0 < τ)
    (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hP : ⟪z,p⟫_ℝ = ‖p‖^2) (hv : ⟪v,p⟫_ℝ = 0) :
    let u := radialFactor δ (‖z‖ ^ 2)
    let c := (2*τ)⁻¹ * (u ^ 3 * ρ)
    radialTrace δ (‖z‖ ^ 2) * (ρ / τ) ≤
      ρ * gaussianParticleLoss τ z v +
        (2*c + (2 * τ)⁻¹ * (u ^ 3 * (-ρ / (2*τ)) - 6 * δ * u ^ 2 * ρ) * ‖p‖^2 +
          c * ⟪v,z⟫_ℝ) := by
  intro u c
  obtain ⟨h₀,h₁,_⟩ := radialFactor_bounds hδ (sq_nonneg ‖z‖)
  have hN : 0 ≤ ‖z‖ ^ 2 - ‖p‖ ^ 2 := by
    have h := sq_nonneg ‖z-p‖
    rw [norm_sub_sq_real,hP] at h
    linarith only [h]
  have hA := mul_nonneg (mul_nonneg (pow_nonneg h₀ 3) hρ) (normal_square_bound z v p hτ hP hv)
  have hB := mul_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ h₀ h₁ (n := 3))) hρ)
    (gaussianParticleLoss_nonneg hτ z v)
  have hC := mul_nonneg (show 0 ≤ 3 * δ * u ^ 2 * ρ / τ by positivity) hN
  apply sub_nonneg.mp
  convert add_nonneg (add_nonneg hA hB) hC using 1
  dsimp only [radialTrace, c, u]
  field_simp
  ring

variable [FiniteDimensional ℝ E]

private theorem hasCompactSupport_radialGaussianField {δ : ℝ} (hδ : 0 < δ)
    (T s : ℝ) (y : E) :
    HasCompactSupport (fun x ↦ radialGaussianTest δ T s y x • (x-y)) := by
  apply compactSupport_of_zero_outside (isCompact_closedBall y (Real.sqrt δ⁻¹))
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
  have h : 1 ≤ δ * ‖x-y‖^2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx.le 2
    rw [Real.sq_sqrt (inv_nonneg.mpr hδ.le)] at hsq
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ hδ).mp hsq
  simp [radialGaussianTest, radialFactor, max_eq_left (sub_nonpos.mpr h)]

private theorem radialGaussianTest_pointwise (q : SurfaceVarifoldPoint E) (H y : E)
    {δ T s : ℝ} (hδ : 0 < δ) (hs : s < T) (hOrth : ⟪H,q.2.val (q.1-y)⟫_ℝ = 0) :
    let z := q.1-y
    let ρ := backwardGaussian 2 T z s
    let Y (x : E) := radialGaussianTest δ T s y x • (x-y)
    radialTrace δ (‖z‖ ^ 2) * (ρ / (T-s)) ≤
      ρ * gaussianParticleLoss (T-s) z H +
        (surfaceVarifoldDivergence Y q + ⟪H,Y q.1⟫_ℝ) := by
  intro z ρ Y
  have hP : ⟪z,q.2.val z⟫_ℝ = ‖q.2.val z‖ ^ 2 := by
    obtain ⟨L,_,hL⟩ := q.2.property
    rw [← hL]
    have ho := L.starProjection_inner_eq_zero z (L.starProjection z) (L.starProjection_apply_mem z)
    rw [inner_sub_left,real_inner_self_eq_norm_sq] at ho
    exact sub_eq_zero.mp ho
  have hd := (contDiff_radialGaussianTest δ T s y).differentiable (by norm_num)
  dsimp only [Y]
  rw [surfaceVarifoldDivergence_smul_displacement hd y,radialGaussianTest_derivative,
    real_inner_smul_right, hP]
  exact radialTrace_bound z H _ (sub_pos.mpr hs) hδ (backwardGaussian_pos 2 hs z).le hP hOrth

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E]

private theorem material_integral_flux_zero (S : ProperImmersedSurfaceSlice M E)
    (Y : E → E) (hY : ContDiff ℝ 1 Y) (hc : HasCompactSupport Y) :
    let f (x : M) := surfaceVarifoldDivergence Y (S.position x, S.tangentPlane x) +
      ⟪S.meanCurvature x,Y (S.position x)⟫_ℝ
    Integrable f S.area ∧ (∫ x, f x ∂S.area) = 0 := by
  let := S.area_compact_finite
  let G (x : M) := (S.position x, S.tangentPlane x)
  have hG : Measurable G := (S.proper.continuous.prodMk S.continuous_tangentPlane).measurable
  have hd := (continuous_surfaceVarifoldDivergence hY).aestronglyMeasurable (μ := S.area.map G)
  obtain ⟨hi,hk,he⟩ := firstVariation_immersedMaterialSurfaceVarifold
    S.charts S.inverse S.cover S.position S.proper S.chartSmooth S.inverseMeasurable
    S.inverse_eq S.transitions S.smooth S.frameIndependent S.area S.area_chart Y hY hc
  change Integrable (surfaceVarifoldDivergence Y) (S.area.map G) at hi
  change (∫ q, surfaceVarifoldDivergence Y q ∂S.area.map G) =
    -(∫ x, ⟪S.meanCurvature x,Y (S.position x)⟫_ℝ ∂S.area) at he
  rw [integrable_map_measure hd hG.aemeasurable] at hi
  rw [integral_map hG.aemeasurable hd] at he
  exact ⟨hi.add hk,(integral_add hi hk).trans (eq_neg_iff_add_eq_zero.mp he)⟩

private theorem integral_radialTrace_tendsto {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Q f : X → ℝ)
    (hQ : Measurable Q) (hQ₀ : ∀ x, 0 ≤ Q x) (hf : Integrable f μ) :
    Tendsto (fun δ ↦ ∫ x, radialTrace δ (Q x) * f x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, f x ∂μ)) := by
  have hcont : Continuous (fun z : ℝ × ℝ ↦ radialTrace z.1 z.2) := by
    unfold radialTrace radialFactor
    fun_prop
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ 4 * ‖f x‖) ?_ ?_
    (hf.norm.const_mul 4) ?_
  · exact Eventually.of_forall fun δ ↦
      (hcont.measurable.comp (measurable_const.prodMk hQ)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact Eventually.of_forall fun x ↦ by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_radialTrace_le hδ (hQ₀ x)) (norm_nonneg _)
  · refine Eventually.of_forall fun x ↦ ?_
    have hδ : Tendsto (fun δ : ℝ ↦ radialTrace δ (Q x)) (𝓝[>] 0) (𝓝 (radialTrace 0 (Q x))) :=
      (show Continuous (fun δ : ℝ ↦ radialTrace δ (Q x)) from
        hcont.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
    simpa [radialTrace, radialFactor] using hδ.mul_const (f x)

/-- First variation under compact radial tests, followed by exhaustion at
this single time. The right hand side is allowed to be infinite. -/
private theorem gaussian_normalization_le_particle_loss
    (S : ProperImmersedSurfaceSlice M E) (y : E) {T s : ℝ} (hs : s < T)
    (hfinite : (∫⁻ x, ENNReal.ofReal (backwardGaussian 2 T (S.position x-y) s / (T-s))
      ∂S.area) < ⊤) :
    (∫⁻ x, ENNReal.ofReal (backwardGaussian 2 T (S.position x-y) s / (T-s)) ∂S.area) ≤
      ∫⁻ x, ENNReal.ofReal (backwardGaussian 2 T (S.position x-y) s *
        gaussianParticleLoss (T-s) (S.position x-y) (S.meanCurvature x)) ∂S.area := by
  let z (x : M) := S.position x-y
  let Q (x : M) := ‖z x‖ ^ 2
  let w (x : M) := backwardGaussian 2 T (z x) s
  let f (x : M) := w x / (T-s)
  let g (x : M) := w x * gaussianParticleLoss (T-s) (z x) (S.meanCurvature x)
  change (∫⁻ x, ENNReal.ofReal (f x) ∂S.area) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂S.area
  by_cases hg : (∫⁻ x, ENNReal.ofReal (g x) ∂S.area) = ⊤
  · exact hg ▸ le_top
  have hz : Continuous z := S.proper.continuous.sub continuous_const
  have hQ : Continuous Q := hz.norm.pow 2
  have hw : Continuous w := by
    unfold w backwardGaussian
    fun_prop
  have hf : Continuous f := hw.div_const _
  have hgc : Continuous g := by
    have hH := S.continuous_meanCurvature
    unfold g gaussianParticleLoss
    fun_prop
  have hf₀ : 0 ≤ᵐ[S.area] f := Eventually.of_forall fun x ↦
    div_nonneg (backwardGaussian_pos 2 hs (z x)).le (sub_nonneg.mpr hs.le)
  have hg₀ : 0 ≤ᵐ[S.area] g := Eventually.of_forall fun x ↦
    mul_nonneg (backwardGaussian_pos 2 hs (z x)).le
      (gaussianParticleLoss_nonneg (sub_pos.mpr hs) _ _)
  have hfi : Integrable f S.area :=
    ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hf₀).mpr hfinite⟩
  have hgi : Integrable g S.area :=
    ⟨hgc.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hg₀).mpr (lt_top_iff_ne_top.mpr hg)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hf₀, ← ofReal_integral_eq_lintegral_ofReal hgi hg₀]
  apply ENNReal.ofReal_le_ofReal
  refine le_of_tendsto (integral_radialTrace_tendsto S.area Q f hQ.measurable
    (fun x ↦ sq_nonneg _) hfi) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  let Y (x : E) := radialGaussianTest δ T s y x • (x-y)
  have hY : ContDiff ℝ 1 Y :=
    (contDiff_radialGaussianTest δ T s y).smul (contDiff_id.sub contDiff_const)
  obtain ⟨hi,he⟩ := material_integral_flux_zero S Y hY
    (hasCompactSupport_radialGaussianField hδ T s y)
  have htest : Integrable (fun x ↦ radialTrace δ (Q x) * f x) S.area := by
    have hc : Continuous (fun x ↦ radialTrace δ (Q x) * f x) := by
      unfold radialTrace radialFactor
      fun_prop
    refine (hfi.norm.const_mul 4).mono' hc.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_radialTrace_le hδ (sq_nonneg _)) (norm_nonneg _)
  refine (integral_mono htest (hgi.add hi) (fun x ↦ ?_)).trans ?_
  · exact radialGaussianTest_pointwise (S.position x,S.tangentPlane x) (S.meanCurvature x) y
      hδ hs (S.inner_meanCurvature_tangentProjection_eq_zero x _)
  · simp only [Pi.add_apply]
    rw [integral_add hgi hi, he, add_zero]

end LeanGeometry.Ilmanen1995
