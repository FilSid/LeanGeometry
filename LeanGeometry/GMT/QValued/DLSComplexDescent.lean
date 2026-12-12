module

public import LeanGeometry.GMT.QValued.DLSComplexTransfer

/-! # Weak descent through the branched covering

DLS Lemma 3.12, (3.24). Instead of pasting weak derivatives along the
cut, test the upstairs weak derivative with the adjugate of the power
differential times a pulled-back test function. The two derivatives of
the coefficients cancel by the Cauchy–Riemann equations. The tests are
smooth even at the branch point.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric TauCeti TopologicalSpace
open scoped ContDiff ENNReal ComplexConjugate

local notation "𝔻" => (ball (0:ℂ) 1)
local notation "μ" => (volume.restrict 𝔻)

variable {Q : ℕ}

private def cofactor (Q : ℕ) (v z : ℂ) : ℂ := conj v * ((Q:ℂ) * z^(Q-1))

private def ax (Q : ℕ) (v z : ℂ) := (cofactor Q v z).re
private def ay (Q : ℕ) (v z : ℂ) := -(cofactor Q v z).im

private theorem cofactor_smooth (Q : ℕ) (v : ℂ) :
    ContDiff ℝ ∞ (ax Q v) ∧ ContDiff ℝ ∞ (ay Q v) := by
  have hd : ContDiff ℝ ∞ (cofactor Q v) := by unfold cofactor; fun_prop
  exact ⟨Complex.reCLM.contDiff.comp hd,(Complex.imCLM.contDiff.comp hd).neg⟩

private theorem cofactor_deriv (Q : ℕ) (v z : ℂ) :
    fderiv ℝ (ax Q v) z 1 + fderiv ℝ (ay Q v) z Complex.I = 0 := by
  have hd : DifferentiableAt ℂ (cofactor Q v) z := by unfold cofactor; fun_prop
  have h := hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hx := Complex.reCLM.hasFDerivAt.comp z h
  have hy := (Complex.imCLM.hasFDerivAt.comp z h).neg
  change fderiv ℝ (Complex.reCLM ∘ cofactor Q v) z 1 +
    fderiv ℝ (-(Complex.imCLM ∘ cofactor Q v)) z Complex.I = 0
  rw [hx.fderiv,hy.fderiv]
  simp [Complex.mul_im]

private theorem cofactor_identity (Q : ℕ) (v z : ℂ) :
    dlsPowerDifferential Q z (ax Q v z • 1 + ay Q v z • Complex.I) =
      dlsPowerJac Q z • v := by
  have h : ax Q v z • 1 + ay Q v z • Complex.I = conj (cofactor Q v z) := by
    apply Complex.ext <;> simp [ax,ay,Complex.real_smul]
  rw [h]
  let w := (Q:ℂ) * z^(Q-1)
  change conj (conj v * w) * w = ‖w‖^2 • v
  rw [map_mul,starRingEnd_self_apply,mul_assoc,mul_comm (conj w),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.real_smul,mul_comm]

private theorem cofactor_test {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (Q : ℕ) (v z : ℂ) :
    fderiv ℝ (ax Q v * (φ ∘ fun x => x^Q)) z 1 +
      fderiv ℝ (ay Q v * (φ ∘ fun x => x^Q)) z Complex.I =
    dlsPowerJac Q z * fderiv ℝ φ (z^Q) v := by
  have hd := ((hφ.differentiable (by simp)) _).hasFDerivAt.comp z (dlsPower_hasFDerivAt Q z)
  obtain ⟨hx,hy⟩ := cofactor_smooth Q v
  have hx' := ((hx.differentiable (by simp)) z).hasFDerivAt.mul hd
  have hy' := ((hy.differentiable (by simp)) z).hasFDerivAt.mul hd
  have he := congrArg (fderiv ℝ φ (z^Q)) (cofactor_identity Q v z)
  simp only [map_add,map_smul,smul_eq_mul] at he
  rw [hx'.fderiv,hy'.fderiv]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul,Function.comp_apply]
  linarith only [he,congrArg (fun a => φ (z^Q) * a) (cofactor_deriv Q v z)]

variable {E : Type*} [NormedAddCommGroup E]

section
variable [NormedSpace ℝ E] [CompleteSpace E]
  {f u : ℂ → E} {v : ℂ}

private theorem disk_weak_iff (hf : MemLp f 2 μ) (hu : MemLp u 2 μ) :
    HasWeakLineDerivOn volume (dlsUnitBall ℂ) f u v ↔
      ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ 𝔻 →
        (∫ z in 𝔻, fderiv ℝ φ z v • f z) = -(∫ z in 𝔻, φ z • u z) := by
  rw [hasWeakLineDerivOn_iff (dls_ball_locallyIntegrable hf) (dls_ball_locallyIntegrable hu)]
  have he (φ : ℂ → ℝ) (hd : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ 𝔻) :
      ((∫ z in 𝔻, fderiv ℝ φ z v • f z) = -(∫ z in 𝔻, φ z • u z)) ↔
      ((∫ z, lineDeriv ℝ φ z v • f z) = -(∫ z, φ z • u z)) := by
    have h₁ : ∀ z ∉ 𝔻, fderiv ℝ φ z v • f z = 0 := by
      intro z hz
      have h : fderiv ℝ φ z = 0 := not_ne_iff.mp fun hne =>
        hz (hs (support_fderiv_subset ℝ hne))
      simp [h]
    have h₂ : ∀ z ∉ 𝔻, φ z • u z = 0 := by
      intro z hz
      rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hs h)),zero_smul]
    simp_rw [setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
      setIntegral_eq_integral_of_forall_compl_eq_zero h₂,
      ((hd.differentiable (by simp)) _).lineDeriv_eq_fderiv]
  refine ⟨fun h φ hd hs => (he φ hd hs).mpr (h _ hd ?_ hs),
    fun h φ hd _ hs => (he φ hd hs).mp (h φ hd hs)⟩
  exact (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset (isClosed_tsupport _)
    (hs.trans ball_subset_closedBall)


omit [CompleteSpace E] in
private theorem disk_cont_smul {φ : ℂ → ℝ} (hφ : Continuous φ) (hf : MemLp f 2 μ) :
    IntegrableOn (fun x => φ x • f x) 𝔻 := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) 1).bddAbove_image hφ.norm.continuousOn
  refine (hf.integrable (by norm_num)).bdd_smul C hφ.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  exact hC (mem_image_of_mem _ (ball_subset_closedBall hz))

private theorem test_derivative {D : ℂ → ℂ →L[ℝ] E} (hf : DLSBallGradient f D)
    {φ : ℂ → ℝ} (hQ : 0 < Q) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ 𝔻) (v : ℂ) :
    (∫ z in 𝔻, (dlsPowerJac Q z * fderiv ℝ φ (z^Q) v) • f z) =
      -(∫ z in 𝔻, φ (z^Q) • D z (ax Q v z • 1 + ay Q v z • Complex.I)) := by
  let test (a : ℂ → ℝ) := a * (φ ∘ fun z => z ^ Q)
  have h (a : ℂ → ℝ) (ha : ContDiff ℝ ∞ a) (w : ℂ) :
      (∫ z in 𝔻, fderiv ℝ (test a) z w • f z) = -(∫ z in 𝔻, test a z • D z w) ∧
      IntegrableOn (fun z => fderiv ℝ (test a) z w • f z) 𝔻 ∧
      IntegrableOn (fun z => test a z • D z w) 𝔻 := by
    have hd : ContDiff ℝ ∞ (test a) := ha.mul (hφ.comp (by fun_prop))
    have ht : tsupport (test a) ⊆ 𝔻 := by
      refine tsupport_mul_subset_right.trans ((tsupport_comp_subset_preimage φ
        (show Continuous (fun z : ℂ => z ^ Q) by fun_prop)).trans ?_)
      intro z hz
      have hm : z^Q ∈ 𝔻 := hs hz
      rw [mem_ball,dist_zero_right] at hm ⊢
      rwa [← pow_lt_one_iff_of_nonneg (norm_nonneg _) hQ.ne',← norm_pow]
    exact ⟨(disk_weak_iff hf.1 (hf.2.1 w)).mp (hf.2.2.hasWeakLineDerivOn w) _ hd ht,
      disk_cont_smul ((hd.continuous_fderiv (by simp)).clm_apply continuous_const) hf.1,
      disk_cont_smul hd.continuous (hf.2.1 w)⟩
  obtain ⟨h₁,hx,hx'⟩ := h (ax Q v) (cofactor_smooth Q v).1 1
  obtain ⟨h₂,hy,hy'⟩ := h (ay Q v) (cofactor_smooth Q v).2 Complex.I
  have he := congrArg₂ (· + ·) h₁ h₂
  rw [← integral_add hx hy, ← neg_add,← integral_add hx' hy'] at he
  refine Eq.trans (integral_congr_ae (.of_forall ?_)) (he.trans (congrArg Neg.neg
    (integral_congr_ae (.of_forall ?_))))
  · intro z
    dsimp only [test]
    rw [← cofactor_test hφ,add_smul]
  · intro z
    simp only [test,Pi.mul_apply,Function.comp_apply,map_add,map_smul,smul_add,
      ← mul_smul,mul_comm (φ _)]

end

variable [InnerProductSpace ℝ E] [CompleteSpace E]
  {g : ℂ → E} {D : ℂ → ℂ →L[ℝ] E}

/-- A full distributional descent on the disk, including the origin.
One may choose any fixed inverse branch for the descended differential. -/
theorem DLSBallGradient.descend (hg : DLSBallGradient (fun z : ℂ => g (z^Q)) D)
    (i : Fin Q) : DLSBallGradient g (dlsDescend i D) := by
  have hQ := Nat.zero_lt_of_lt i.isLt
  have h₁ := dlsPowerJac_memLp hQ hg.1
  have h₂ := hg.descend_memLp i
  refine ⟨h₁,h₂,hasWeakFDerivOn_iff.mpr fun v => (disk_weak_iff h₁ (h₂ v)).mpr ?_⟩
  intro φ hφ hs
  have he := test_derivative hg hQ hφ hs v
  have hi := disk_cont_smul (φ := fun x => fderiv ℝ φ x v)
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) h₁
  have hi' := disk_cont_smul hφ.continuous (h₂ v)
  have hQ' : (Q:ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  apply smul_right_injective E hQ'
  dsimp only
  rw [smul_neg,← dlsPowerJac_integral hQ hi,← dlsPowerJac_integral hQ hi']
  refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_)) (he.trans
    (congrArg Neg.neg (integral_congr_ae ?_)))
  · dsimp only
    rw [smul_smul]
  filter_upwards [hg.descend_pullback i] with z hz
  rw [← hz,cofactor_identity,map_smul,smul_comm]

end LeanGeometry.QValued
