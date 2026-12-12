module

public import LeanGeometry.GMT.QValued.DLSComplexTrace
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Sharp Wirtinger inequality for absolutely continuous loops

An elementary competitor for the planar estimate of DLS Proposition 3.10
interpolates the loop radially to its mean. Parseval's identity, applied to
the loop and its a.e. derivative, gives the sharp constant needed in (3.27).
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped Topology ENNReal NNReal

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))

private theorem period_pos : 0 < 𝓛 := by positivity

/-- Integration by parts for an absolutely continuous vector field on an interval. -/
theorem dls_ac_integration_by_parts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b : ℝ} {f : ℝ → E} {g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hd : IntervalIntegrable (deriv f) volume a b) :
    (∫ t in a..b, deriv g t • f t) =
      g b • f b - g a • f a - ∫ t in a..b, g t • deriv f t := by
  suffices ∀ e : E →L[ℝ] ℝ, e (∫ t in a..b, deriv g t • f t) =
      e (g b • f b - g a • f a - ∫ t in a..b, g t • deriv f t) by
    rw [← sub_eq_zero]
    by_contra hn
    obtain ⟨e,_,he⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr hn)
    rw [map_sub,this e,sub_self] at he
    exact hn (norm_eq_zero.mp he.symm)
  intro e
  have he := e.lipschitzWith.comp_absolutelyContinuousOnInterval hf
  rw [map_sub,map_sub,← e.intervalIntegral_comp_comm
    (hg.intervalIntegrable_deriv.smul_continuousOn hf.continuousOn),
    ← e.intervalIntegral_comp_comm (hd.continuousOn_smul hg.continuousOn)]
  simp only [map_smul,smul_eq_mul]
  calc
    _ = ∫ t in a..b, (e ∘ f) t * deriv g t := by simp [mul_comm]
    _ = _ := by
      rw [he.integral_mul_deriv_eq_deriv_mul hg]
      simp only [Function.comp_apply,mul_comm _ (g b),mul_comm _ (g a)]
      congr 1
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hf.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht ht'
      rw [(e.hasFDerivAt.comp_hasDerivAt t (ht (uIoc_subset_uIcc ht')).hasDerivAt).deriv,mul_comm]

private theorem loop_deriv_coeff {g : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g 0 𝓛)
    (hp : g 𝓛 = g 0) (k : ℤ) :
    fourierCoeffOn period_pos (fun t => Complex.ofReal (deriv g t)) k =
      (Complex.I * k) * fourierCoeffOn period_pos (fun t => (g t:ℂ)) k := by
  let h (t : ℝ) := fourier (-k) (t : AddCircle 𝓛)
  have hh (x : ℝ) : HasDerivAt h (-(Complex.I * k) * h x) x := by
    have h' := hasDerivAt_fourier_neg 𝓛 k x
    convert h' using 2
    push_cast
    field_simp
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt
  have hd : deriv h = fun t => -(Complex.I * k) * h t := funext fun t => (hh t).deriv
  have hcd : Continuous (deriv h) := hd ▸ continuous_const.mul hc
  have h1 : ContDiff ℝ 1 h := contDiff_one_iff_deriv.mpr
    ⟨fun t => (hh t).differentiableAt,hcd⟩
  have hb := dls_ac_integration_by_parts h1.contDiffOn.absolutelyContinuousOnInterval hg
    (hcd.intervalIntegrable _ _)
  have he : h 𝓛 = h 0 := by
    unfold h
    rw [AddCircle.coe_period,AddCircle.coe_zero]
  rw [hp,he,sub_self,zero_sub,hd] at hb
  simp only [Complex.real_smul,mul_left_comm (g _ : ℂ) (-(Complex.I * k))] at hb
  rw [intervalIntegral.integral_const_mul, neg_mul,neg_neg] at hb
  rw [fourierCoeffOn_eq_integral,fourierCoeffOn_eq_integral,sub_zero]
  simp only [smul_eq_mul,Complex.real_smul]
  simp only [mul_comm _ (h _)] at hb
  rw [mul_left_comm]
  exact congrArg (Complex.ofReal (1 / 𝓛) * ·) hb


theorem dls_loop_memLp {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : AbsolutelyContinuousOnInterval g 0 𝓛) :
    MemLp g 2 (volume.restrict 𝓘) := by
  obtain ⟨C,hC⟩ := hg.exists_bound
  have hc := hg.continuousOn
  rw [uIcc_of_le period_pos.le] at hc hC
  exact MemLp.of_bound (hc.aestronglyMeasurable measurableSet_Icc) C
    ((ae_restrict_mem measurableSet_Icc).mono hC)

private theorem real_loop_zero {g : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g 0 𝓛)
    (hp : g 𝓛 = g 0) (hd : MemLp (deriv g) 2 (volume.restrict 𝓘))
    (h0 : ∫ t in 𝓘, g t = 0) :
    (∫ t in 𝓘, ‖g t‖^2) ≤ ∫ t in 𝓘, ‖deriv g t‖^2 := by
  have h1 := (dls_loop_memLp hg).continuousLinearMap_comp Complex.ofRealCLM
  have h2 := hd.continuousLinearMap_comp Complex.ofRealCLM
  rw [← restrict_Ioc_eq_restrict_Icc] at h1 h2 h0 ⊢
  have ht := hasSum_sq_fourierCoeffOn period_pos h1
  have hd' := hasSum_sq_fourierCoeffOn period_pos h2
  apply (mul_le_mul_iff_right₀ (inv_pos.mpr period_pos)).mp
  simp only [Complex.ofRealCLM_apply,Complex.norm_real,sub_zero,smul_eq_mul,
    intervalIntegral.integral_of_le period_pos.le] at ht hd'
  refine hasSum_le ?_ ht hd'
  intro k
  rw [loop_deriv_coeff hg hp,norm_mul,norm_mul,Complex.norm_I,one_mul]
  by_cases hk : k = 0
  · subst k
    simp only [fourierCoeffOn_eq_integral,neg_zero,fourier_zero,one_smul,
      intervalIntegral.integral_of_le period_pos.le,integral_complex_ofReal,h0]
    simp
  · have hk' : 1 ≤ ‖(k:ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hk
    exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) hk') _


variable {n : ℕ} {f : ℝ → Source n}

private theorem loop_integral_coords (hf : MemLp f 2 (volume.restrict 𝓘)) :
    (∫ t in 𝓘, ‖f t‖^2) = ∑ i : Fin n, ∫ t in 𝓘, ‖f t i‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2]
  refine integral_finsetSum _ fun i _ => ?_
  have hm := hf.continuousLinearMap_comp (EuclideanSpace.proj i : Source n →L[ℝ] ℝ)
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm

theorem dls_loop_wirtinger_zero (hf : AbsolutelyContinuousOnInterval f 0 𝓛)
    (hp : f 𝓛 = f 0) (hd : MemLp (deriv f) 2 (volume.restrict 𝓘))
    (h0 : ∫ t in 𝓘, f t = 0) :
    (∫ t in 𝓘, ‖f t‖^2) ≤ ∫ t in 𝓘, ‖deriv f t‖^2 := by
  rw [loop_integral_coords (dls_loop_memLp hf),loop_integral_coords hd]
  refine Finset.sum_le_sum fun i _ => ?_
  let e : Source n →L[ℝ] ℝ := EuclideanSpace.proj i
  have he : deriv (e ∘ f) =ᵐ[volume.restrict 𝓘] (fun t => e (deriv f t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae hf.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht ht'
    exact (e.hasFDerivAt.comp_hasDerivAt t
      (ht' (by rw [uIcc_of_le period_pos.le]; exact ht)).hasDerivAt).deriv
  have h₀ : ∫ t in 𝓘, (e ∘ f) t = 0 := by
    simp only [Function.comp_apply]
    rw [e.integral_comp_comm ((dls_loop_memLp hf).integrable (by norm_num)),h0,map_zero]
  have h := real_loop_zero (e.lipschitzWith.comp_absolutelyContinuousOnInterval hf)
    (congrArg e hp) ((hd.continuousLinearMap_comp e).ae_eq he.symm) h₀
  exact h.trans_eq (integral_congr_ae (he.mono fun t ht => congrArg (fun v => ‖v‖^2) ht))

/-- The average of a loop in angular coordinates. -/
@[expose] def dlsLoopMean (f : ℝ → Source n) := 𝓛⁻¹ • ∫ t in 𝓘, f t

/-- The sharp periodic Wirtinger inequality for a Euclidean Sobolev loop. -/
theorem dls_loop_wirtinger (hf : AbsolutelyContinuousOnInterval f 0 𝓛)
    (hp : f 𝓛 = f 0) (hd : MemLp (deriv f) 2 (volume.restrict 𝓘)) :
    (∫ t in 𝓘, ‖f t - dlsLoopMean f‖^2) ≤ ∫ t in 𝓘, ‖deriv f t‖^2 := by
  let u (t : ℝ) := f t - dlsLoopMean f
  have hu : AbsolutelyContinuousOnInterval u 0 𝓛 :=
    hf.sub ((contDiff_const (c := dlsLoopMean f)).contDiffOn.absolutelyContinuousOnInterval)
  have he : deriv u = deriv f := funext fun _ => deriv_sub_const _
  rw [← he] at hd ⊢
  refine dls_loop_wirtinger_zero hu (by simp [hp]) hd ?_
  rw [integral_sub ((dls_loop_memLp hf).integrable (by norm_num)) (integrable_const _),
    setIntegral_const,Real.volume_real_Icc_of_le period_pos.le,sub_zero,dlsLoopMean,
    smul_inv_smul₀ period_pos.ne',sub_self]

end LeanGeometry.QValued
