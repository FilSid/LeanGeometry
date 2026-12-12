module

public import LeanGeometry.GMT.QValued.DLSBranchProfile
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Weak derivatives of the homogeneous branch

Pair against a smooth compactly supported test function, then integrate
in polar coordinates. The angular endpoint terms cancel by periodicity.
The radial boundary terms vanish by the factor r^(β+1) and the support condition.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TauCeti
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "𝔻" => (ball (0:ℂ) 1)
local notation "𝓡" => (Set.prod (Ioo (0:ℝ) 1) (Ioo 0 𝓛))
local notation "𝓣" => (TestFunction (dlsUnitBall ℂ) ℝ ⊤)

variable {n : ℕ} {h : ℝ → Source n} {β : ℝ}

private def radialTest (β : ℝ) (φ : 𝓣) (t r : ℝ) := r^(β+1) * φ (r • dlsPhase t)

private def angularTest (φ : 𝓣) (v : ℂ) (r t : ℝ) :=
  ⟪dlsTangent t,v⟫ * φ (r • dlsPhase t)

private theorem radialTest_deriv (hβ : 0 < β) (φ : 𝓣) (t r : ℝ) :
    deriv (radialTest β φ t) r =
      (β+1)*r^β*φ (r • dlsPhase t) + r^(β+1) * fderiv ℝ φ (r • dlsPhase t) (dlsPhase t) := by
  have hd := ((φ.contDiff.differentiable (by simp)) (r • dlsPhase t)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).smul_const (dlsPhase t))
  have he := ((Real.hasDerivAt_rpow_const (p:=β+1) (Or.inr (by linarith))).mul hd).deriv
  simp only [one_smul,add_sub_cancel_right] at he
  exact he

private theorem angularTest_deriv (φ : 𝓣) (v : ℂ) (r t : ℝ) :
    deriv (angularTest φ v r) t =
      -⟪dlsPhase t,v⟫ * φ (r • dlsPhase t) +
        ⟪dlsTangent t,v⟫ * (r * fderiv ℝ φ (r • dlsPhase t) (dlsTangent t)) := by
  have hd := ((φ.contDiff.differentiable (by simp)) (r • dlsPhase t)).hasFDerivAt.comp_hasDerivAt t
    ((dlsPhase_deriv t).const_smul r)
  have he := (((dlsTangent_deriv t).inner ℝ (hasDerivAt_const t v)).mul hd).deriv
  simp only [map_smul,smul_eq_mul,inner_zero_right,zero_add,inner_neg_left] at he
  exact he

private theorem radialTest_integral (hβ : 0 < β) (φ : 𝓣) (t : ℝ) :
    (∫ r in Icc (0:ℝ) 1, deriv (radialTest β φ t) r) = 0 := by
  have hc : ContDiff ℝ 1 (radialTest β φ t) := by
    have hφ : ContDiff ℝ 1 φ := φ.contDiff.of_le (by simp)
    have hr : ContDiff ℝ 1 (fun r : ℝ => r ^ (β+1)) :=
      contDiff_iff_contDiffAt.mpr fun _ => Real.contDiffAt_rpow_const (n:=1)
        (Or.inr (by push_cast; linarith))
    exact hr.mul (hφ.comp (contDiff_id.smul contDiff_const))
  have he := hc.contDiffOn.absolutelyContinuousOnInterval.integral_deriv_eq_sub (a := 0) (b := 1)
  have hs : φ (dlsPhase t) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    have h' : dlsPhase t ∈ 𝔻 := φ.tsupport_subset ht
    simp [mem_ball,dlsPhase_norm] at h'
  rw [intervalIntegral.integral_of_le zero_le_one,restrict_Ioc_eq_restrict_Icc] at he
  simpa [radialTest,hs,Real.zero_rpow (by linarith : β+1 ≠ 0)] using he

private theorem angularTest_integral (φ : 𝓣) (v : ℂ) (r : ℝ)
    (hh : AbsolutelyContinuousOnInterval h 0 𝓛)
    (hp : h 𝓛 = h 0) (hd : MemLp (deriv h) 2 (volume.restrict 𝓘)) :
    (∫ t in 𝓘, deriv (angularTest φ v r) t • h t +
      angularTest φ v r t • deriv h t) = 0 := by
  have ht : ContDiff ℝ 1 dlsTangent := contDiff_const.mul (dlsPhase_smooth.of_le (by simp))
  have hφ : ContDiff ℝ 1 φ := φ.contDiff.of_le (by simp)
  have hc : ContDiff ℝ 1 (angularTest φ v r) :=
    (ht.inner ℝ contDiff_const).mul (hφ.comp ((contDiff_const (c:=r)).smul
      (show ContDiff ℝ 1 dlsPhase from dlsPhase_smooth.of_le (by simp))))
  have ha := hc.contDiffOn.absolutelyContinuousOnInterval (a := 0) (b := 𝓛)
  have hL : 0 ≤ 𝓛 := by positivity
  have hd' := (intervalIntegrable_iff_integrableOn_Icc_of_le hL).mpr (hd.integrable (by norm_num))
  have he := dls_ac_integration_by_parts hh ha hd'
  have he' : angularTest φ v r 𝓛 = angularTest φ v r 0 := by
    simp only [angularTest,dlsTangent,dlsPhase_zero,dlsPhase_period]
  rw [he',hp,sub_self,zero_sub] at he
  rw [← restrict_Ioc_eq_restrict_Icc,← intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_add (ha.intervalIntegrable_deriv.smul_continuousOn hh.continuousOn)
      (hd'.continuousOn_smul ha.continuousOn),he,neg_add_cancel]

private def radialTerm (β : ℝ) (φ : 𝓣) (v : ℂ) (h : ℝ → Source n) (p : ℝ × ℝ) :=
  deriv (radialTest β φ p.2) p.1 • (⟪dlsPhase p.2,v⟫ • h p.2)

private def pairTest (β : ℝ) (φ : 𝓣) (v : ℂ) (h : ℝ → Source n) (z : ℂ) :=
  lineDeriv ℝ φ z v • dlsBranch β h z + φ z • dlsBranchFrame β h z v

private theorem pairTest_polar (hβ : 0 < β) (φ : 𝓣) (v : ℂ) (h : ℝ → Source n)
    {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioc 0 𝓛) :
    r • pairTest β φ v h ((r:ℂ) * dlsPhase t) - radialTerm β φ v h (r,t) =
      r ^ β • (deriv (angularTest φ v r) t • h t + angularTest φ v r t • deriv h t) := by
  have he (A : ℂ →L[ℝ] ℝ) :
      A v = ⟪dlsPhase t,v⟫ * A (dlsPhase t) + ⟪dlsTangent t,v⟫ * A (dlsTangent t) := by
    simpa only [map_add,map_smul,smul_eq_mul] using (congrArg A (dlsFrame_expand t v)).symm
  simp only [pairTest,radialTerm,dlsBranch_phase hr ht,dlsBranchFrame_apply,dlsAngle_phase hr ht,
    norm_mul,dlsPhase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  simp only [radialTest_deriv hβ,angularTest_deriv,angularTest,
    ((φ.contDiff.differentiable (by simp)) _).lineDeriv_eq_fderiv,← Complex.real_smul]
  have heβ : r ^ β = r ^ (β-1) * r := by
    rw [← Real.rpow_add_one hr.ne',sub_add_cancel]
  rw [he,Real.rpow_add_one hr.ne',heβ]
  module


private theorem radialTerm_integrable (hβ : 0 < β) (φ : 𝓣) (v : ℂ)
    (hh : AbsolutelyContinuousOnInterval h 0 𝓛) :
    IntegrableOn (radialTerm β φ v h) 𝓡 := by
  have hph := dlsPhase_smooth.continuous
  have hφ := φ.contDiff.continuous
  have hφ' := φ.contDiff.continuous_fderiv (by simp)
  have hr : Continuous (fun p : ℝ × ℝ => deriv (radialTest β φ p.2) p.1) := by
    simp only [radialTest_deriv hβ]
    fun_prop (disch := first | positivity | linarith)
  have hh' := hh.continuousOn
  rw [uIcc_of_le (show 0 ≤ 𝓛 by positivity)] at hh'
  have hh₁ : ContinuousOn (fun p => h p.2) (Icc (0:ℝ) 1 ×ˢ 𝓘) :=
    hh'.comp continuous_snd.continuousOn (fun _ hx => hx.2)
  have hv : Continuous (fun p : ℝ × ℝ => ⟪dlsPhase p.2,v⟫) :=
    (hph.comp continuous_snd).inner continuous_const
  have hc : ContinuousOn (radialTerm β φ v h) (Icc (0:ℝ) 1 ×ˢ 𝓘) :=
    hr.continuousOn.smul (hv.continuousOn.smul hh₁)
  exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

private theorem pairTest_integral (hβ : 0 < β) (φ : 𝓣) (v : ℂ)
    (hh : AbsolutelyContinuousOnInterval h 0 𝓛)
    (hp : h 𝓛 = h 0) (hd : MemLp (deriv h) 2 (volume.restrict 𝓘))
    (hi : IntegrableOn (pairTest β φ v h) 𝔻) :
    (∫ z in 𝔻, pairTest β φ v h z) = 0 := by
  let F (p : ℝ × ℝ) := p.1 • pairTest β φ v h ((p.1:ℂ) * dlsPhase p.2)
  have hF : IntegrableOn F 𝓡 := (dls_polar_disk _).1.mp hi
  have hR := radialTerm_integrable hβ φ v hh
  rw [(dls_polar_disk _).2]
  change (∫ p in 𝓡, F p) = 0
  suffices (∫ p in 𝓡, F p) = ∫ p in 𝓡, radialTerm β φ v h p by
    rw [this,dls_polar_measure,integral_prod_symm _ (by rw [← dls_polar_measure]; exact hR)]
    simp only [radialTerm,integral_smul_const,radialTest_integral hβ,zero_smul,integral_zero]
  rw [← sub_eq_zero,← integral_sub hF hR,dls_polar_measure,
    integral_prod _ (by rw [← dls_polar_measure]; exact hF.sub hR)]
  rw [← restrict_Ioo_eq_restrict_Icc]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  trans ∫ t in 𝓘, r ^ β • (deriv (angularTest φ v r) t • h t + angularTest φ v r t • deriv h t)
  · rw [← restrict_Ioc_eq_restrict_Icc]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht => pairTest_polar hβ φ v h hr.1 ht
  · rw [integral_smul,angularTest_integral φ v r hh hp hd,smul_zero,Pi.zero_apply]

/-- The homogeneous branch has a genuine square integrable weak derivative on the disk. -/
theorem dlsBranch_gradient (hβ : 0 < β) (hh : AbsolutelyContinuousOnInterval h 0 𝓛)
    (hp : h 𝓛 = h 0) (hd : MemLp (deriv h) 2 (volume.restrict 𝓘)) :
    DLSBallGradient (dlsBranch β h) (dlsBranchFrame β h) := by
  have h₁ := dlsBranch_memLp hβ (dls_loop_memLp hh)
  have h₂ := dlsBranchFrame_memLp hβ (dls_loop_memLp hh) hd
  refine ⟨h₁,h₂,hasWeakFDerivOn_iff.mpr (fun v => ?_)⟩
  have hf := dls_ball_locallyIntegrable h₁
  have hg := dls_ball_locallyIntegrable (h₂ v)
  refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance,hf,hg,?_⟩
  intro φ
  rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
    ← setIntegral_smul_eq_integral_smul]
  have hf' := (integrable_lineDeriv_smul_of_locallyIntegrableOn hf φ v).restrict (s := 𝔻)
  have hg' := (φ.integrable_smul hg).restrict (s := 𝔻)
  have he := pairTest_integral hβ φ v hh hp hd (hf'.add hg')
  unfold pairTest at he
  rw [integral_add hf' hg'] at he
  exact eq_neg_of_add_eq_zero_left he

end LeanGeometry.QValued
