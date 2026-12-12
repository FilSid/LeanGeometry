module

public import LeanGeometry.GMT.QValued.DLSBranchConformal
import LeanGeometry.GMT.QValued.DLSPairComparison
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Conformality from the centered pair comparison

Stretch along an arbitrary unit direction and its orthogonal complement.
The Jacobian and the error in the density estimate contribute no linear
term. Stationarity forces both squared directional norms to agree.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff ComplexConjugate
attribute [local instance] matchingMetric

variable {n k : ℕ}
local notation "X" => Source 2
local notation "Y" => Source n
local notation "𝔹" => ball (0:X) 1
local notation "𝒟" => dlsUnitBall X
local notation "𝔹c" => closedBall (0:X) 1

private theorem stationary {a b : ℝ}
    (h : ∀ t : ℝ, |t| < 1 → (1-t^2)^3 * (a+b) ≤
      (1+t^2)^2 * ((1-t)^2 * a + (1+t)^2 * b)) : a = b := by
  let p (t : ℝ) := (1+t^2)^2 * ((1-t)^2 * a + (1+t)^2 * b) - (1-t^2)^3 * (a+b)
  have hm : IsLocalMin p 0 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with t ht
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs] at ht
    simpa [p] using sub_nonneg.mpr (h t ht)
  have hc (c : ℝ) := hasDerivAt_const (0:ℝ) c
  have hd := hasDerivAt_id' (0:ℝ)
  have h₁ := (((hc 1).fun_sub hd).fun_pow 2).fun_mul (hc a)
  have h₂ := (((hc 1).fun_add hd).fun_pow 2).fun_mul (hc b)
  have h₃ := (((hc 1).fun_add (hd.fun_pow 2)).fun_pow 2).fun_mul (h₁.fun_add h₂)
  have h₄ := (((hc 1).fun_sub (hd.fun_pow 2)).fun_pow 3).fun_mul (hc (a+b))
  have he := hm.hasDerivAt_eq_zero (h₃.fun_sub h₄)
  norm_num at he
  linarith

private theorem axes {u : ℂ} (hu : ‖u‖ = 1) (t : ℝ) :
    dlsStretch (-((t:ℂ)*u^2)) u = (1-t) • u ∧
    dlsStretch (-((t:ℂ)*u^2)) (Complex.I*u) = (1+t) • (Complex.I*u) := by
  have hw : u^2 * conj u = u := by
    rw [sq,mul_assoc,Complex.mul_conj',hu]
    norm_num
  simp only [dlsStretch_apply,map_mul,Complex.conj_I,Complex.real_smul,Complex.ofReal_sub,
    Complex.ofReal_add,Complex.ofReal_one]
  constructor
  · rw [neg_mul,mul_assoc,hw]
    ring
  · linear_combination (t:ℂ) * Complex.I * hw

private theorem axes_density (A : ℂ →L[ℝ] Y) {u : ℂ} (hu : ‖u‖ = 1) (t : ℝ) :
    dlsPlaneDensity (dlsUnstretch A ((t:ℂ)*u^2)) =
      ((1-t)^2 * ‖A u‖^2 + (1+t)^2 * ‖A (Complex.I*u)‖^2) / (1-t^2)^2 := by
  have h := dlsPlaneDensity_mul (dlsUnstretch A ((t:ℂ)*u^2)) u
  rw [hu,one_pow,one_mul] at h
  rw [← h]
  obtain ⟨h₁,h₂⟩ := axes hu t
  simp only [dlsUnstretch,smul_apply,ContinuousLinearMap.comp_apply,
    h₁,h₂,map_smul,norm_smul,norm_mul,norm_pow,hu,one_pow,mul_one,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,mul_pow,inv_pow]
  ring

private theorem eq_norm_of_comparison (A : ℂ →L[ℝ] Y)
    (h : ∀ c : ℂ, ‖c‖ < 1 →
      dlsPlaneDensity A ≤ (1+‖c‖^2)^2 * dlsPlaneDensity (dlsUnstretch A c) / (1-‖c‖^2))
    (u : ℂ) (hu : ‖u‖ = 1) : 2*‖A u‖^2 = dlsPlaneDensity A := by
  have hu' := dlsPlaneDensity_mul A u
  rw [hu,one_pow,one_mul] at hu'
  have he : ‖A u‖^2 = ‖A (Complex.I*u)‖^2 := by
    refine stationary fun t ht => ?_
    have hc : ‖(t:ℂ)*u^2‖ = |t| := by simp [hu]
    have hh := h _ (hc.trans_lt ht)
    rw [hc,sq_abs,axes_density A hu,← hu'] at hh
    have hp : 0 < 1-t^2 := by nlinarith [sq_abs t,abs_nonneg t]
    field_simp at hh
    linarith
  linarith

theorem dls_conformal_pair (n : ℕ) [NeZero n] : DLSConformalPair n := by
  intro k A hk hm z w h
  have he := eq_norm_of_comparison A (dlsPair_comparison A hk hm)
  by_cases hz : z = 0
  · rw [hz,norm_zero] at h
    rw [hz,norm_eq_zero.mp h.symm]
  have hw := norm_ne_zero_iff.mp (h ▸ norm_ne_zero_iff.mpr hz : ‖w‖ ≠ 0)
  have hu (x : ℂ) (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hzw := (he _ (hu z hz)).trans (he _ (hu w hw)).symm
  rw [map_smul,map_smul,norm_smul,norm_smul,h] at hzw
  have hn := norm_ne_zero_iff.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hw))
  apply mul_left_cancel₀ hn
  apply (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hzw

/-- Proposition 5.1. The coefficients of all nonzero branches are injective,
including the case of integral degree with three or more distinct branches. -/
theorem dls_proposition_5_1 {Q : ℕ} [NeZero n] [NeZero Q] {α : ℝ} {F : X → Sym Y Q}
    (hα : 0 < α)
    (hc : ContinuousOn F 𝔹) (hh : IsDLSHomogeneous F 0 1 α) (hm : IsDirMinimizing 𝒟 F)
    (hz : ∀ x ∈ 𝔹, sheetBarycenter (F x) = 0)
    (hn : ∃ x ∈ 𝔹, F x ≠ Sym.replicate Q 0) :
    ∃ k P s S m, DLSMonomialExpansion F α k P s S m ∧
      (P = 1 → 2 ≤ S.card ∨ 0 < s) ∧
      ∀ g ∈ S, ∃ A : ℂ →L[ℝ] Source n, Function.Injective A ∧ g = dlsMonomial P k A :=
  dls_proposition_5_1_of_conformal (dls_conformal_pair n) hα hc hh hm hz hn

end LeanGeometry.QValued
