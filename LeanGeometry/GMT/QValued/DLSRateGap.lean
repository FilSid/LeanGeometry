module

public import LeanGeometry.GMT.QValued.DLSRateProjection

/-! # Two spectral bands and the uniform positive gap in (5.20)

The low modes satisfy the reverse Wirtinger inequality. The remainder
satisfies a strict higher-frequency Wirtinger bound. These two bounds
suffice, with two radial powers, for the comparison (5.15).
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Metric Filter Set
open scoped Topology NNReal ComplexConjugate

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "μ" => volume.restrict 𝓘

private theorem period_pos : 0 < 𝓛 := by positivity

variable {E : Type*} [NormedAddCommGroup E] {a b : ℝ}

/-- Squared angular L² norm in radians. -/
@[expose] def dlsLoopSq (g : ℝ → E) := ∫ t in 𝓘, ‖g t‖^2

theorem dlsCoeff_deriv {g : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g 0 𝓛)
    (hp : g 𝓛 = g 0) (k : ℤ) :
    dlsCoeff (deriv g) k = (Complex.I * k) * dlsCoeff g k := by
  unfold dlsCoeff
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



private theorem parseval {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    HasSum (fun i => ‖dlsCoeff f i‖^2) (𝓛⁻¹ * dlsLoopSq f) := by
  have hp := hf.continuousLinearMap_comp Complex.ofRealCLM
  unfold dlsLoopSq
  rw [← restrict_Ioc_eq_restrict_Icc] at hp ⊢
  simpa only [dlsCoeff,Complex.ofRealCLM_apply,Complex.norm_real,sub_zero,smul_eq_mul,
    intervalIntegral.integral_of_le period_pos.le] using hasSum_sq_fourierCoeffOn period_pos hp

private theorem split_sq {f u v : ℝ → ℝ}
    (hf : MemLp f 2 μ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (he : ∀ i, ‖dlsCoeff f i‖^2 = ‖dlsCoeff u i‖^2 + ‖dlsCoeff v i‖^2) :
    dlsLoopSq f = dlsLoopSq u + dlsLoopSq v := by
  apply mul_left_cancel₀ (inv_pos.mpr period_pos).ne'
  rw [mul_add]
  exact (parseval hf).unique (((parseval hu).add (parseval hv)).congr_fun he)

theorem dls_smooth_loop_deriv_memLp [NormedSpace ℝ E] {g : ℝ → E} (hg : ContDiff ℝ 1 g) :
    MemLp (deriv g) 2 μ := by
  have hc := hg.continuous_deriv le_rfl
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s:=𝓘))
  exact MemLp.of_bound hc.aestronglyMeasurable C ((ae_restrict_mem measurableSet_Icc).mono hC)

theorem dls_loop_deriv_sub [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g u : ℝ → E}
    (hg : AbsolutelyContinuousOnInterval g 0 𝓛) (hd : MemLp (deriv g) 2 μ)
    (hu : ContDiff ℝ 1 u) : MemLp (deriv (g-u)) 2 μ := by
  refine (hd.sub (dls_smooth_loop_deriv_memLp hu)).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hg.boundedVariationOn.ae_differentiableAt_of_mem_uIcc]
    with t ht he
  exact ((he (uIcc_of_le period_pos.le ▸ ht)).hasDerivAt.sub
    ((hu.differentiable one_ne_zero) t).hasDerivAt).deriv.symm

/-- Orthogonality in both the value and derivative norms, and estimates
for the low and high bands. -/
theorem dls_scalar_gap {f : ℝ → ℝ} (hb : 0 < b) (hab : b ≤ ⌊a⌋ + (1:ℝ))
    (hf : AbsolutelyContinuousOnInterval f 0 𝓛) (hp : f 𝓛 = f 0)
    (hd : MemLp (deriv f) 2 μ) :
    let u := dlsLow ⌊a⌋ f
    let v := f - u
    dlsLoopSq f = dlsLoopSq u + dlsLoopSq v ∧
    dlsLoopSq (deriv f) = dlsLoopSq (deriv u) + dlsLoopSq (deriv v) ∧
    dlsLoopSq (deriv u) ≤ a^2 * dlsLoopSq u ∧ b^2 * dlsLoopSq v ≤ dlsLoopSq (deriv v) := by
  intro u v
  have hsm := dlsLow_smooth ⌊a⌋ f
  have hu : AbsolutelyContinuousOnInterval u 0 𝓛 := hsm.contDiffOn.absolutelyContinuousOnInterval
  have hv : AbsolutelyContinuousOnInterval v 0 𝓛 := hf.sub hu
  have hp' : u 𝓛 = u 0 := dlsLow_period _ _
  have hp'' : v 𝓛 = v 0 := congrArg₂ (· - ·) hp hp'
  have hdu := dls_smooth_loop_deriv_memLp hsm
  have hdv := dls_loop_deriv_sub hf hd hsm
  have hl := inv_pos.mpr period_pos
  refine ⟨split_sq (dls_loop_memLp hf) (dls_loop_memLp hu) (dls_loop_memLp hv) ?_,
    split_sq hd hdu hdv ?_,?_,?_⟩
  · intro i
    unfold v u
    rw [dlsCoeff_low,dlsCoeff_high hf]
    split <;> simp
  · intro i
    rw [dlsCoeff_deriv hf hp,dlsCoeff_deriv hu hp',dlsCoeff_deriv hv hp'']
    unfold v u
    rw [dlsCoeff_low,dlsCoeff_high hf]
    split <;> simp
  · apply (mul_le_mul_iff_right₀ hl).mp
    rw [mul_left_comm _ (a^2)]
    refine hasSum_le ?_ (parseval hdu) ((parseval (dls_loop_memLp hu)).mul_left _)
    intro i
    rw [dlsCoeff_deriv hu hp',norm_mul,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_intCast,mul_pow]
    by_cases hi : i ∈ Finset.Icc (-⌊a⌋) ⌊a⌋
    · have hi' := Int.le_floor.mp (abs_le.mpr (Finset.mem_Icc.mp hi))
      rw [Int.cast_abs] at hi'
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hi' _) (sq_nonneg _)
    · simp [u,dlsCoeff_low,hi]
  · apply (mul_le_mul_iff_right₀ hl).mp
    rw [mul_left_comm _ (b^2)]
    refine hasSum_le ?_ ((parseval (dls_loop_memLp hv)).mul_left _) (parseval hdv)
    intro i
    rw [dlsCoeff_deriv hv hp'',norm_mul,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_intCast,mul_pow]
    by_cases hi : i ∈ Finset.Icc (-⌊a⌋) ⌊a⌋
    · simp [v,u,dlsCoeff_high hf,hi]
    have hi' : ⌊a⌋ + 1 ≤ |i| := by
      rw [Finset.mem_Icc,← abs_le] at hi
      omega
    have hl' : (⌊a⌋:ℝ) + 1 ≤ |(i:ℝ)| := by exact_mod_cast hi'
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le (hab.trans hl') _) (sq_nonneg _)

/-- The uniform gap (5.20) simultaneously for every possible multiplicity. -/
theorem dls_uniform_gap (α : ℝ) (Q : ℕ) : ∃ γ > (0:ℝ), ∀ P : ℕ, 0 < P → P ≤ Q →
    (α+γ) * P ≤ ⌊α*P⌋ + (1:ℝ) := by
  induction Q with
  | zero => exact ⟨1,one_pos,fun _ h h' => (h.not_ge h').elim⟩
  | succ Q ih =>
    obtain ⟨γ,hγ,h⟩ := ih
    let r : ℝ := (Q+1 : ℕ)
    have hr : 0 < r := by unfold r; positivity
    let c := ((⌊α*r⌋:ℝ) + 1 - α*r) / r
    have hc : 0 < c := div_pos (sub_pos.mpr (Int.lt_floor_add_one _)) hr
    refine ⟨min γ c,lt_min hγ hc,fun P hP hP' => ?_⟩
    rcases Nat.eq_or_lt_of_le hP' with rfl|hle
    · apply le_trans (mul_le_mul_of_nonneg_right (add_le_add_right (min_le_right γ c) α) hr.le)
      change (α+c)*r ≤ ⌊α*r⌋ + (1:ℝ)
      unfold c
      rw [add_mul,div_mul_cancel₀ _ hr.ne']
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right (add_le_add_right (min_le_left γ c) α)
      (Nat.cast_nonneg P)) (h _ hP (Nat.le_of_lt_succ hle))

end LeanGeometry.QValued
