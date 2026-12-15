module

import all LeanGeometry.Ilmanen1995.SlicewiseGaussianFlux
import all LeanGeometry.Ilmanen1995.WeakShrinkerRadialMonotonicity
import all LeanGeometry.Ilmanen1995.SlicewiseGaussianVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A compact perturbation of the Gaussian mass

The constant part of the test is handled by full Gaussian flux, the
perturbation by a compactly supported first variation. -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The constant term is kept separately for exhaustion at infinity. -/
private def GaussianAdmissible (f : E → ℝ) (c K ε : ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ 0 ≤ ε ∧
    ∀ x, 1 ≤ c + f x ∧ c + f x + ε ≤ K ∧ ‖fderiv ℝ f x‖^2 ≤ ε * (c + f x - 1)

variable {f : E → ℝ} {c K ε : ℝ}

private theorem GaussianAdmissible.constants (h : GaussianAdmissible f c K ε) :
    0 ≤ K - ε ∧ 0 ≤ K := by
  obtain ⟨h1,h2,_⟩ := h.2.2.2 0
  constructor <;> linarith [h.2.2.1]

private theorem GaussianAdmissible.cross_term (h : GaussianAdmissible f c K ε)
    (x v : E) {τ : ℝ} (hτ : 0 < τ) :
    fderiv ℝ f x v / Real.sqrt τ ≤ ε/τ + (c + f x - 1) * (‖v‖^2 / 2) := by
  obtain ⟨h1,_,hd⟩ := h.2.2.2 x
  have hb := sub_nonneg.mpr h1
  have he := h.2.2.1
  have hs := Real.sqrt_pos.mpr hτ
  have hu : fderiv ℝ f x v ≤ ‖fderiv ℝ f x‖ * ‖v‖ :=
    (le_abs_self _).trans ((fderiv ℝ f x).le_opNorm v)
  have hn := mul_le_mul_of_nonneg_right hd (sq_nonneg ‖v‖)
  refine (div_le_div_of_nonneg_right hu hs.le).trans ?_
  have ht : (‖fderiv ℝ f x‖ * ‖v‖ / Real.sqrt τ)^2 ≤
      2 * (ε/τ) * ((c + f x - 1) * (‖v‖^2 / 2)) := by
    rw [div_pow,Real.sq_sqrt hτ.le,mul_pow]
    field_simp
    linarith only [hn]
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  nlinarith only [ht,sq_nonneg (ε/τ),sq_nonneg ((c + f x - 1) * (‖v‖^2/2))]

private noncomputable def perturbedLoss (f : E → ℝ) (c K τ : ℝ) (z v : E) : ℝ :=
  let x := (Real.sqrt τ)⁻¹ • z
  (K - (c + f x))/τ + (c + f x)*gaussianParticleLoss τ z v -
    fderiv ℝ f x (v + (2*τ)⁻¹ • z) / Real.sqrt τ

private theorem GaussianAdmissible.loss_le (h : GaussianAdmissible f c K ε)
    (z v : E) {τ : ℝ} (hτ : 0 < τ) :
    gaussianParticleLoss τ z v ≤ perturbedLoss f c K τ z v := by
  let x := (Real.sqrt τ)⁻¹ • z
  obtain ⟨h1,h2,_⟩ := h.2.2.2 x
  have hd := h.cross_term x (v + (2*τ)⁻¹ • z) hτ
  have hl : ‖v + (2*τ)⁻¹ • z‖^2 / 2 ≤ gaussianParticleLoss τ z v := by
    linarith only [twice_gaussian_loss z v hτ,sq_nonneg ‖v‖,
      show 0 ≤ ‖z‖^2 / (4*τ^2) by positivity]
  have ht := div_le_div_of_nonneg_right (le_sub_iff_add_le'.mpr h2) hτ.le
  unfold perturbedLoss
  dsimp only
  change gaussianParticleLoss τ z v ≤ (K - (c+f x))/τ + (c+f x) * gaussianParticleLoss τ z v -
    fderiv ℝ f x (v + (2*τ)⁻¹ • z) / Real.sqrt τ
  linarith only [hd,ht,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h1)]

private noncomputable def gaussianSpatialTest (f : E → ℝ) (T s : ℝ) (y z : E) :=
  (2*(T-s))⁻¹ * (backwardGaussian 2 T (z-y) s * f ((Real.sqrt (T-s))⁻¹ • (z-y)))

private theorem gaussianSpatialTest_contDiff (hf : ContDiff ℝ 1 f) (T s : ℝ) (y : E) :
    ContDiff ℝ 1 (gaussianSpatialTest f T s y) := by
  have h : ContDiff ℝ 1 (fun x : E ↦ x-y) := contDiff_id.sub contDiff_const
  have hw : ContDiff ℝ 1 (fun x : E ↦ backwardGaussian 2 T (x-y) s) := by
    unfold backwardGaussian
    exact contDiff_const.mul ((h.norm_sq ℝ).neg.div_const _).exp
  exact contDiff_const.mul (hw.mul (hf.comp (h.const_smul _)))

private theorem gaussianSpatialTest_deriv (hf : ContDiff ℝ 1 f) (T s : ℝ) (y z v : E) :
    let u := z-y
    let x := (Real.sqrt (T-s))⁻¹ • u
    let w := backwardGaussian 2 T u s
    fderiv ℝ (gaussianSpatialTest f T s y) z v =
      (2*(T-s))⁻¹ * (w * (fderiv ℝ f x v / Real.sqrt (T-s)) +
        f x * (-w / (2*(T-s))) * ⟪u,v⟫_ℝ) := by
  intro u x w
  have hz := (hasFDerivAt_id (𝕜 := ℝ) z).sub_const y
  have hw := (hasFDerivAt_backwardGaussian_space 2 T s u).comp z hz
  have hx := (hf.differentiable_one x).hasFDerivAt.comp z (hz.const_smul ((Real.sqrt (T-s))⁻¹))
  have hd := ((hw.mul hx).const_mul (2*(T-s))⁻¹).fderiv
  change fderiv ℝ (gaussianSpatialTest f T s y) z = _ at hd
  rw [hd]
  simp only [add_apply,_root_.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    innerSL_apply_apply,ContinuousLinearMap.id_apply,Function.comp_apply,id_eq,Pi.smul_apply,
    map_smul]
  dsimp only [u,x,w]
  ring

private theorem gaussianSpatialField_compact (hc : HasCompactSupport f)
    {T s : ℝ} (hs : s < T) (y : E) :
    HasCompactSupport (fun z ↦ gaussianSpatialTest f T s y z • (z-y)) := by
  let a := Real.sqrt (T-s)
  have ha : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hs)
  apply compactSupport_of_zero_outside (hc.image
    (show Continuous (fun x : E ↦ a • x + y) by fun_prop))
  intro z hz
  have hn : a⁻¹ • (z-y) ∉ tsupport f := by
    intro h
    exact hz ⟨_,h,by simp only [smul_inv_smul₀ ha.ne',sub_add_cancel]⟩
  have he : f (a⁻¹ • (z-y)) = 0 := notMem_tsupport_iff_eventuallyEq.mp hn |>.self_of_nhds
  change ((2*(T-s))⁻¹ * (_ * f (a⁻¹ • (z-y)))) • (z-y) = 0
  rw [he,mul_zero,mul_zero,zero_smul]

variable [FiniteDimensional ℝ E]

private theorem perturbed_flux_eq (hf : ContDiff ℝ 1 f)
    (q : SurfaceVarifoldPoint E) (H y : E) {T s : ℝ} (hs : s < T) :
    let z := q.1-y
    let p := q.2.val z
    let w := backwardGaussian 2 T z s
    let x := (Real.sqrt (T-s))⁻¹ • z
    let Y (v : E) := gaussianSpatialTest f T s y v • (v-y)
    surfaceVarifoldDivergence Y q + ⟪H,Y q.1⟫_ℝ =
      w * (f x * gaussianFlux (T-s) z H p +
        (2*(T-s))⁻¹ * fderiv ℝ f x p / Real.sqrt (T-s)) := by
  intro z p w x Y
  have hd := (gaussianSpatialTest_contDiff hf T s y).differentiable_one
  dsimp only [Y]
  rw [surfaceVarifoldDivergence_smul_displacement hd y,
    gaussianSpatialTest_deriv hf,real_inner_smul_right,plane_inner_projection]
  dsimp only [gaussianFlux,gaussianSpatialTest,z,p,w,x]
  have hτ := sub_pos.mpr hs
  have hσ := Real.sqrt_pos.mpr hτ
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
private theorem perturbed_loss_flux (c K : ℝ) (f : E → ℝ) (z v p : E) {τ : ℝ} (hτ : 0 < τ)
    (hP : ⟪z,p⟫_ℝ = ‖p‖^2) (hv : ⟪v,p⟫_ℝ = 0) :
    let x := (Real.sqrt τ)⁻¹ • z
    let R := v + (2*τ)⁻¹ • (z-p)
    perturbedLoss f c K τ z v + c * gaussianFlux τ z v p +
      (f x * gaussianFlux τ z v p + (2*τ)⁻¹ * fderiv ℝ f x p / Real.sqrt τ) =
      K/τ + (c + f x) * ‖R‖ ^ 2 - fderiv ℝ f x R / Real.sqrt τ := by
  intro x R
  rw [gaussianFlux_eq z v p hτ hP hv]
  dsimp only [perturbedLoss,R,x]
  simp only [map_add,map_smul,map_sub,smul_eq_mul]
  ring

set_option maxHeartbeats 650000 in
private theorem GaussianAdmissible.pointwise (h : GaussianAdmissible f c K ε)
    (q : SurfaceVarifoldPoint E) (H y : E) {T s : ℝ} (hs : s < T)
    (hv : ⟪H,q.2.val (q.1-y)⟫_ℝ = 0) :
    let z := q.1-y
    let p := q.2.val z
    let w := backwardGaussian 2 T z s
    let Y (v : E) := gaussianSpatialTest f T s y v • (v-y)
    (K-ε) * (w/(T-s)) + w * ‖H + (2*(T-s))⁻¹ • (z-p)‖^2 ≤
      w * perturbedLoss f c K (T-s) z H + c * (w * gaussianFlux (T-s) z H p) +
        (surfaceVarifoldDivergence Y q + ⟪H,Y q.1⟫_ℝ) := by
  intro z p w Y
  let x := (Real.sqrt (T-s))⁻¹ • z
  let R := H + (2*(T-s))⁻¹ • (z-p)
  have hτ := sub_pos.mpr hs
  have h1 : 1 ≤ c + f x := (h.2.2.2 x).1
  have hr : (K-ε)/(T-s) + ‖R‖^2 ≤
      K/(T-s) + (c+f x)*‖R‖^2 - fderiv ℝ f x R / Real.sqrt (T-s) := by
    rw [sub_div]
    linarith only [h.cross_term x R hτ,mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg ‖R‖)]
  rw [← perturbed_loss_flux c K f z H p hτ (plane_inner_projection _ _) hv] at hr
  dsimp only [Y]
  rw [perturbed_flux_eq h.1 _ _ _ hs]
  convert mul_le_mul_of_nonneg_left hr (backwardGaussian_pos 2 hs z).le using 1 <;>
    dsimp only [z,p,w,x,R] <;> ring

end LeanGeometry.Ilmanen1995
