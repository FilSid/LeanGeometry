module

public import LeanGeometry.GMT.QValued.DLSComplexWirtinger
public import Mathlib.Analysis.Fourier.AddCircle

/-! # Angular Fourier projections for Proposition 5.2

A finite symmetric truncation of the Fourier series of a real loop has
real values, is smooth, and preserves exactly the indicated coefficients.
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

variable {N : ℤ} {f : ℝ → ℝ}

/-- Fourier coefficient of a real loop viewed as a complex-valued function. -/
@[expose] def dlsCoeff (f : ℝ → ℝ) (i : ℤ) : ℂ :=
  fourierCoeffOn (show 0 < 𝓛 by positivity) (fun t => (f t : ℂ)) i

theorem dlsCoeff_conj (f : ℝ → ℝ) (i : ℤ) : conj (dlsCoeff f i) = dlsCoeff f (-i) := by
  simp only [dlsCoeff,fourierCoeffOn_eq_integral,sub_zero,
    intervalIntegral.integral_of_le period_pos.le,smul_eq_mul,Complex.real_smul,
    map_mul,Complex.conj_ofReal,← integral_conj,neg_neg]
  simp only [fourier_neg,starRingEnd_self_apply]

@[expose] def dlsPartialFourier (N : ℤ) (f : ℝ → ℝ) : AddCircle 𝓛 → ℂ :=
  ∑ i ∈ Finset.Icc (-N) N, fun t => dlsCoeff f i * fourier i t

private theorem dlsPartialFourier_real (N : ℤ) (f : ℝ → ℝ) (t : AddCircle 𝓛) :
    ((dlsPartialFourier N f t).re : ℂ) = dlsPartialFourier N f t := by
  apply Complex.conj_eq_iff_re.mp
  simp only [dlsPartialFourier,Finset.sum_apply,map_sum]
  have hneg (i : ℤ) (hi : i ∈ Finset.Icc (-N) N) : -i ∈ Finset.Icc (-N) N := by
    simp only [Finset.mem_Icc] at *
    omega
  exact Finset.sum_nbij' (-·) (-·) hneg hneg (fun _ _ => neg_neg _)
    (fun _ _ => neg_neg _) (fun i _ => by rw [map_mul,dlsCoeff_conj,fourier_neg])

/-- The real angular modes with integer frequency between -N and N. -/
@[expose] def dlsLow (N : ℤ) (f : ℝ → ℝ) (t : ℝ) :=
  (dlsPartialFourier N f (t : AddCircle 𝓛)).re

theorem dlsLow_period (N : ℤ) (f : ℝ → ℝ) : dlsLow N f 𝓛 = dlsLow N f 0 := by
  rw [dlsLow,dlsLow,AddCircle.coe_period,AddCircle.coe_zero]

theorem dlsLow_smooth (N : ℤ) (f : ℝ → ℝ) : ContDiff ℝ 1 (dlsLow N f) := by
  unfold dlsLow dlsPartialFourier
  simp only [Finset.sum_apply,fourier_coe_apply]
  have hc : ContDiff ℝ 1 (fun t : ℝ => (t:ℂ)) := Complex.ofRealCLM.contDiff
  apply Complex.reCLM.contDiff.comp
  fun_prop

private theorem dlsPartialFourier_coeff (N : ℤ) (f : ℝ → ℝ) (j : ℤ) :
    let : Fact (0 < 𝓛) := ⟨period_pos⟩
    fourierCoeff (dlsPartialFourier N f) j = if j ∈ Finset.Icc (-N) N then dlsCoeff f j else 0 := by
  intro inst
  unfold dlsPartialFourier
  rw [fourierCoeff.sum _ (fun i t => dlsCoeff f i * fourier i t) (fun i _ =>
    (continuous_const.mul (fourier (T:=𝓛) i).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),Finset.sum_apply]
  simp only [fourierCoeff.const_mul,fourierCoeff_fourier,Pi.single_apply]
  simp [mul_ite]

theorem dlsCoeff_low (N : ℤ) (f : ℝ → ℝ) (j : ℤ) :
    dlsCoeff (dlsLow N f) j = if j ∈ Finset.Icc (-N) N then dlsCoeff f j else 0 := by
  let : Fact (0 < 𝓛) := ⟨period_pos⟩
  rw [← dlsPartialFourier_coeff N f j,fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [dlsCoeff,fourierCoeffOn_eq_integral,dlsLow,dlsPartialFourier_real,fourier_coe_apply,sub_zero,zero_add]

theorem dlsCoeff_high (hf : AbsolutelyContinuousOnInterval f 0 𝓛) (N j : ℤ) :
    dlsCoeff (f - dlsLow N f) j = if j ∈ Finset.Icc (-N) N then 0 else dlsCoeff f j := by
  have hl : ContinuousOn f (uIcc 0 𝓛) := hf.continuousOn
  have he (g : ℝ → ℝ) (hg : ContinuousOn g (uIcc 0 𝓛)) :
      IntervalIntegrable (fun t => fourier (-j) (t : AddCircle (𝓛-0)) * (g t:ℂ)) volume 0 𝓛 :=
    ((show Continuous (fun t : ℝ => fourier (-j) (t : AddCircle (𝓛-0))) by
      simp only [fourier_coe_apply]; fun_prop).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn hg)).intervalIntegrable
  have hb : dlsCoeff (f - dlsLow N f) j = dlsCoeff f j - dlsCoeff (dlsLow N f) j := by
    simp only [dlsCoeff,fourierCoeffOn_eq_integral,sub_zero,smul_eq_mul,Complex.real_smul,
      Pi.sub_apply,Complex.ofReal_sub,mul_sub]
    rw [intervalIntegral.integral_sub (he f hl) (he _ (dlsLow_smooth N f).continuous.continuousOn),
      mul_sub]
  rw [hb,dlsCoeff_low]
  split <;> simp

end LeanGeometry.QValued
