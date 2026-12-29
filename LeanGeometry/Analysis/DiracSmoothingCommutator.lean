module

public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
public import LeanGeometry.Analysis.DiracSmoothingEstimate

/-!
# Friedrichs commutators for scalar complex coefficients

The error in moving a variable-coefficient first derivative through convolution
has a kernel of integral zero. After subtracting the value of the input at the
base point, the Lipschitz estimate on the coefficient cancels the inverse radius
in the differentiated kernel. Only continuity of translations in `Lᵖ` remains.
-/

public section
noncomputable section

open MeasureTheory Filter ContinuousLinearMap
open scoped Topology ENNReal Convolution

namespace DiracSmoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {u a : E → ℂ} {k : E → ℝ}

private def commutatorKernel (k : E → ℝ) (a : E → ℂ) (v x z : E) : ℂ :=
  fderiv ℝ k z v • (a x - a (x - z)) + k z • fderiv ℝ a (x - z) v

omit [FiniteDimensional ℝ E] in
private theorem continuous_commutatorKernel (hk : ContDiff ℝ 1 k) (ha : ContDiff ℝ 1 a)
    (v : E) : Continuous (Function.uncurry (commutatorKernel k a v)) := by
  have hd := hk.continuous_fderiv one_ne_zero
  have he := ha.continuous_fderiv one_ne_zero
  exact ((hd.comp continuous_snd).clm_apply continuous_const).smul
    ((ha.continuous.comp continuous_fst).sub (ha.continuous.comp continuous_sub))
    |>.add ((hk.continuous.comp continuous_snd).smul
      ((he.comp continuous_sub).clm_apply continuous_const))

omit [FiniteDimensional ℝ E] in
private theorem commutatorKernel_sub (hk : ContDiff ℝ 1 k) (ha : ContDiff ℝ 1 a)
    (v x y : E) :
    commutatorKernel k a v x (x - y) =
      fderiv ℝ k (x - y) v • a x + fderiv ℝ (fun t ↦ k (x - t) • a t) y v := by
  have hsub := (hasFDerivAt_const (𝕜 := ℝ) x y).fun_sub (hasFDerivAt_id y)
  have hdk := (hk.differentiable one_ne_zero (x - y)).hasFDerivAt.comp y hsub
  have hprod := hdk.fun_smul (ha.differentiable one_ne_zero y).hasFDerivAt
  change _ = _ + fderiv ℝ (fun t ↦ (k ∘ (x - ·)) t • a t) y v
  rw [hprod.fderiv]
  simp only [commutatorKernel, sub_sub_cancel, add_apply, smul_apply, smulRight_apply,
    comp_apply, neg_apply, id_apply, zero_sub, map_neg, neg_smul,
    Function.comp_apply, smul_sub]
  abel

omit [FiniteDimensional ℝ E] in
private theorem fderiv_dilateKernel (hk : ContDiff ℝ 1 k) (r : ℝ) (z v : E) :
    fderiv ℝ (dilateKernel r k) z v =
      (r ^ Module.finrank ℝ E)⁻¹ * (r⁻¹ * fderiv ℝ k (r⁻¹ • z) v) := by
  have hd := ((hk.differentiable one_ne_zero (r⁻¹ • z)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).fun_const_smul r⁻¹)).const_mul (r ^ Module.finrank ℝ E)⁻¹
  exact (congrArg (fun T : E →L[ℝ] ℝ ↦ T v) hd.fderiv).trans (by
    simp only [smul_apply, comp_apply, id_apply, map_smul, smul_eq_mul])

omit [FiniteDimensional ℝ E] in
private theorem exists_commutator_bound (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k)
    (ha : ContDiff ℝ 1 a) (hac : HasCompactSupport a) (v : E) :
    ∃ w : E → ℝ, Continuous w ∧ HasCompactSupport w ∧
      ∀ r > 0, ∀ x z, ‖commutatorKernel (dilateKernel r k) a v x z‖ ≤
        ‖dilateKernel r w z‖ := by
  obtain ⟨A, hA⟩ := ha.lipschitzWith_of_hasCompactSupport hac one_ne_zero
  obtain ⟨B, hB⟩ := (hac.fderiv_apply ℝ v).exists_bound_of_continuous
    ((ha.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  refine ⟨fun z ↦ ‖fderiv ℝ k z v‖ * (A * ‖z‖) + ‖k z‖ * B, ?_, ?_, ?_⟩
  · exact (((hk.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.mul
      (continuous_const.mul continuous_norm)).add (hk.continuous.norm.mul continuous_const)
  · exact (hkc.fderiv_apply ℝ v).norm.mul_right.add hkc.norm.mul_right
  intro r hr x z
  have hAx : ‖a x - a (x - z)‖ ≤ A * ‖z‖ := by simpa using hA.norm_sub_le x (x - z)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hAx (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))).trans ?_
  refine le_trans ?_ (le_abs_self _)
  rw [fderiv_dilateKernel hk, dilateKernel, dilateKernel, norm_mul, norm_mul, norm_mul,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)),
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  exact le_of_eq (by ring)

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Convolution with a compactly supported unit-mass kernel approaches the identity
in finite `Lᵖ` under dilation. The kernel need not be nonnegative. -/
theorem tendsto_eLpNorm_dilateKernel_convolution_sub {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hu : MemLp u p μ) (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k)
    (hk1 : ∫ z, k z ∂μ = 1) :
    Tendsto (fun r ↦ eLpNorm ((dilateKernel r k ⋆[lsmul ℝ ℝ, μ] u) - u) p μ)
      (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_eLpNorm_integral_mul_translate_sub hp hp' hu hk.continuous hkc
    (R := fun r _ z ↦ (dilateKernel r k z : ℂ))
    (fun r _ ↦ Complex.continuous_ofReal.comp
      ((contDiff_dilateKernel hk r).continuous.comp continuous_snd))
    (fun _ _ _ _ ↦ (Complex.norm_real _).le)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  have hrc := (contDiff_dilateKernel hk r).continuous
  have hrs := hasCompactSupport_dilateKernel hkc hr.ne'
  refine congrArg (fun f : E → ℂ ↦ eLpNorm f p μ) (funext fun x ↦ ?_)
  have hi := (hrs.convolutionExists_left (lsmul ℝ ℝ) hrc (hu.locallyIntegrable hp) x).integrable
  simp only [lsmul_apply] at hi
  simp only [Pi.sub_apply, convolution_lsmul, ← Complex.real_smul, smul_sub]
  rw [integral_sub hi ((hrc.integrable_of_hasCompactSupport hrs).smul_const _),
    integral_smul_const, integral_dilateKernel _ hr, hk1, one_smul]

private theorem fderiv_convolution (hu : LocallyIntegrable u μ)
    (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k) (x v : E) :
    fderiv ℝ (k ⋆[lsmul ℝ ℝ, μ] u) x v = ∫ y, fderiv ℝ k (x - y) v • u y ∂μ := by
  rw [← convolution_flip, (hkc.hasFDerivAt_convolution_right _ hu hk x).fderiv,
    convolution_precompR_apply _ hu (hkc.fderiv ℝ) (hk.continuous_fderiv one_ne_zero) x v]
  rfl

private theorem integral_commutatorKernel (hu : LocallyIntegrable u μ)
    (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k) (ha : ContDiff ℝ 1 a) (x v : E) :
    ∫ z, commutatorKernel k a v x z * (u (x - z) - u x) ∂μ =
      a x * fderiv ℝ (k ⋆[lsmul ℝ ℝ, μ] u) x v -
        ∫ y, -(fderiv ℝ (fun t ↦ k (x - t) • a t) y v) * u y ∂μ := by
  let F := fun y ↦ fderiv ℝ k (x - y) v • a x
  let G := fun y ↦ fderiv ℝ (fun t ↦ k (x - t) • a t) y v
  have hF : Continuous F :=
    (((hk.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).clm_apply
      continuous_const).smul continuous_const
  have hFc : HasCompactSupport F :=
    ((hkc.fderiv_apply ℝ v).comp_homeomorph (Homeomorph.subLeft x)).smul_right
  have hka : ContDiff ℝ 1 (fun t ↦ k (x - t) • a t) :=
    (hk.comp (contDiff_const.sub contDiff_id)).smul ha
  have hkac : HasCompactSupport (fun t ↦ k (x - t) • a t) :=
    (hkc.comp_homeomorph (Homeomorph.subLeft x)).smul_right
  have hG : Continuous G :=
    (hka.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hGc : HasCompactSupport G := hkac.fderiv_apply ℝ v
  have hzero : ∫ y, F y + G y ∂μ = 0 := by
    rw [integral_add (hF.integrable_of_hasCompactSupport hFc)
      (hG.integrable_of_hasCompactSupport hGc)]
    have hF0 : ∫ y, F y ∂μ = 0 := by
      unfold F
      rw [integral_smul_const, integral_sub_left_eq_self (fun z ↦ fderiv ℝ k z v),
        TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hk hkc, zero_smul]
    rw [hF0, zero_add]
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hka hkac v
  have hiF : Integrable (fun y ↦ F y * u y) μ :=
    hu.integrable_smul_left_of_hasCompactSupport hF hFc
  have hiG : Integrable (fun y ↦ G y * u y) μ :=
    hu.integrable_smul_left_of_hasCompactSupport hG hGc
  have hi : Integrable (fun y ↦ (F y + G y) * u y) μ :=
    hu.integrable_smul_left_of_hasCompactSupport (hF.add hG) (hFc.add hGc)
  have hic : Integrable (fun y ↦ (F y + G y) * u x) μ :=
    ((hF.add hG).integrable_of_hasCompactSupport (hFc.add hGc)).mul_const _
  calc
    _ = ∫ y, (F y + G y) * (u y - u x) ∂μ := by
      rw [← integral_sub_left_eq_self _ μ x]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        simp only [commutatorKernel_sub hk ha, sub_sub_cancel, F, G])
    _ = (∫ y, F y * u y ∂μ) + ∫ y, G y * u y ∂μ := by
      simp_rw [mul_sub]
      rw [integral_sub hi hic, integral_mul_const, hzero, zero_mul, sub_zero]
      simp_rw [add_mul]
      exact integral_add hiF hiG
    _ = _ := by
      rw [fderiv_convolution hu hk hkc, ← integral_const_mul]
      simp only [neg_mul, integral_neg, sub_neg_eq_add]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        simp only [F, Complex.real_smul]
        ring)

/-- **Friedrichs' commutator lemma for a first-order term.** With a compactly supported
`C¹` coefficient, applying `a ∂ᵥ` to the smoothing of `u` and smoothing the distribution
`a ∂ᵥ u` differ by a term tending to zero in finite `Lᵖ`. No derivative of `u` is needed. -/
theorem tendsto_eLpNorm_friedrichs_commutator {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hu : MemLp u p μ) (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k)
    (ha : ContDiff ℝ 1 a) (hac : HasCompactSupport a) (v : E) :
    Tendsto (fun r ↦ eLpNorm (fun x ↦
      a x * fderiv ℝ (dilateKernel r k ⋆[lsmul ℝ ℝ, μ] u) x v -
      ∫ y, -(fderiv ℝ (fun t ↦ dilateKernel r k (x - t) • a t) y v) * u y ∂μ) p μ)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨w, hw, hwc, hbound⟩ := exists_commutator_bound hk hkc ha hac v
  have ht := tendsto_eLpNorm_integral_mul_translate_sub hp hp' hu hw hwc
    (R := fun r ↦ commutatorKernel (dilateKernel r k) a v)
    (fun r _ ↦ continuous_commutatorKernel (contDiff_dilateKernel hk r) ha v) hbound
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  refine congrArg (fun f : E → ℂ ↦ eLpNorm f p μ) (funext fun x ↦ ?_)
  exact integral_commutatorKernel (hu.locallyIntegrable hp) (contDiff_dilateKernel hk r)
    (hasCompactSupport_dilateKernel hkc hr.ne') ha x v

/-- Multiplication by an essentially bounded coefficient commutes with smoothing
up to an error tending to zero in finite `Lᵖ`. -/
theorem tendsto_eLpNorm_mul_commutator {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hu : MemLp u p μ) (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k)
    (hk1 : ∫ z, k z ∂μ = 1) (ha : MemLp a ∞ μ) :
    Tendsto (fun r ↦ eLpNorm (fun x ↦
      a x * (dilateKernel r k ⋆[lsmul ℝ ℝ, μ] u) x -
      ∫ y, dilateKernel r k (x - y) • (a y * u y) ∂μ) p μ)
      (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_eLpNorm_dilateKernel_convolution_sub hp hp' hu hk hkc hk1
  have htu := tendsto_eLpNorm_dilateKernel_convolution_sub hp hp' (ha.mul hu) hk hkc hk1
  have hb := (ENNReal.Tendsto.const_mul ht (Or.inr ha.eLpNorm_ne_top)).add htu
  rw [mul_zero, zero_add] at hb
  refine tendsto_const_nhds.squeeze hb (fun _ ↦ zero_le) fun r ↦ ?_
  let f := dilateKernel r k ⋆[lsmul ℝ ℝ, μ] u
  let g := dilateKernel r k ⋆[lsmul ℝ ℝ, μ] (a * u)
  have heq : (fun x ↦ a x * f x - ∫ y, dilateKernel r k (x - y) • (a y * u y) ∂μ) =
      a • (f - u) - (g - a * u) := by
    ext1 x
    simp only [g, convolution_lsmul_swap, Pi.sub_apply, Pi.mul_apply,
      smul_eq_mul, mul_sub, sub_sub_sub_cancel_right]
  rw [heq]
  exact (eLpNorm_sub_le hp).trans (add_le_add_left
    (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos p (zero_lt_one.trans_le hp)) _)

end DiracSmoothing
