module

public import LeanGeometry.GMT.QValued.DLSRateTest
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-! # Monotonicity of a corrected distributional pairing

A one-sided derivative bound suffices for the uniqueness of all possible
subsequential limits. The correction tends to zero with a positive power.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Metric Filter Set Bornology
open scoped Topology
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "𝔹" => (ball (0:Source 2) 1)
local notation "𝒟" => (dlsUnitBall (Source 2))
local notation "X" => Source 2
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "𝓝₊" => 𝓝[>] (0:ℝ)

variable {n Q : ℕ} {α γ R r : ℝ} {x : X} {f g : X → Sym (Source n) Q}
local notation "V" => (Opens.mk (ball x R) isOpen_ball)
local notation "D" => dlsBallEnergy f x
local notation "H" => dlsHeight f x
local notation "I" => dlsFrequency f x
open scoped ContDiff
variable {C H₀ : ℝ} {φ : Sym (Source n) Q → ℝ} {ψ u w : X → ℝ}
local notation "μB" => volume.restrict (ball x R)
local notation "T" => dlsRateTest (φ ∘ f) ψ x R α

open scoped ENNReal

private theorem pairing_bound (hw : MemLp w 2 μB)
    (hde : ∀ r ∈ Ioo 0 R, (∫ y in ball x r, w y^2) ≤ C * (r^(α+1+γ/2))^2)
    (hC : 0 < C) (hr : r ∈ Ioo 0 R)
    (hψ : Continuous ψ) {K : ℝ} (hK : ∀ y, ‖ψ y‖ ≤ K) :
    ‖r^(-((2:ℕ):ℝ)-α-1) * ∫ y in ball x r, w y * ψ (r⁻¹ • (y-x))‖ ≤
      (K * Real.sqrt (volume.real 𝔹) * Real.sqrt C) * r^(γ/2-1) := by
  let μ := volume.restrict (ball x r)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hw' : MemLp w 2 μ :=
    hw.mono_measure (Measure.restrict_mono_set _ (ball_subset_ball hr.2.le))
  have hi := hw'.integrable (by norm_num)
  have hL : MemLp (fun y => ‖w y‖) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]
    exact hw'.norm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => norm_nonneg _) (memLp_const 1) hL
  simp only [μ,one_mul,one_pow,Real.rpow_two,setIntegral_const,smul_eq_mul,mul_one,
    ← Real.sqrt_eq_rpow,Real.norm_eq_abs,sq_abs] at hcs
  have hr' := hr.1
  have hle := hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hde r hr))
    (Real.sqrt_nonneg _))
  have hrp := Real.rpow_nonneg hr'.le (α+1+γ/2)
  rw [Measure.addHaar_real_ball_of_pos _ x hr',show Module.finrank ℝ X = 2 by simp [Source],
    Real.sqrt_mul (by positivity),Real.sqrt_mul hC.le,Real.sqrt_sq hr'.le,Real.sqrt_sq hrp] at hle
  have hK' := (norm_nonneg _).trans (hK 0)
  have hi' : Integrable (fun y => w y * ψ (r⁻¹ • (y-x))) μ :=
    hi.mul_bdd (by fun_prop) (.of_forall fun y => hK _)
  rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg hr'.le _)]
  apply le_trans (mul_le_mul_of_nonneg_left
    ((norm_integral_le_integral_norm _).trans (integral_mono hi'.norm (hi.norm.mul_const K)
      (fun y => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)))))
    (Real.rpow_nonneg hr'.le _))
  rw [integral_mul_const]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hK')
    (Real.rpow_nonneg hr'.le _))
  rw [show r^(γ/2-1) = r^(-((2:ℕ):ℝ)-α-1) * r * r^(α+1+γ/2) by
    rw [← Real.rpow_add_one hr'.ne',← Real.rpow_add hr']; push_cast; ring_nf]
  ring_nf
  exact le_rfl

variable [NeZero n] [NeZero Q]

/-- The rescaled pairing admits a vanishing monotone correction. -/
theorem dls_rate_test_monotone
    (hm : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hD : ∀ r ∈ Ioo 0 R, 0 < D r) (ha : 0 < α) (hγ : 0 < γ) (hC : 0 < C)
    (hb : ∀ r ∈ Ioo 0 R, DLSRateBounds f x α γ C H₀ (α*H₀) r)
    (hl : LipschitzWith 1 φ) (hφ : ∀ t : ℝ, 0 ≤ t → ∀ P, φ (dilate t P) = t * φ P)
    (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ 𝔹) :
    ∃ A : ℝ, MonotoneOn (fun r => T r + A*r^(γ/2)) (Ioo 0 R) := by
  have hcψ : HasCompactSupport ψ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (hs.trans ball_subset_closedBall)
  obtain ⟨K,hK⟩ := hcψ.exists_bound_of_continuous hψ.continuous
  obtain ⟨hu,G,w,hG,hd,he,hw,hde⟩ := dls_rate_coordinate hm hc hD ha hb hl hφ
  let A := K * Real.sqrt (volume.real 𝔹) * Real.sqrt C
  let v (r : ℝ) := r^(-(((2:ℕ):ℝ)+α)-1) * ∫ y in ball x r, w y * ψ (r⁻¹ • (y-x))
  let F (r : ℝ) := T r + (A/(γ/2))*r^(γ/2)
  have ht (r) (hr : r ∈ Ioo 0 R) :
      HasDerivAt F (v r + A*r^(γ/2-1)) r := by
    have h := dls_rate_test_deriv (α:=α) hu hG hd hw he hψ hcψ hs hr
    have h' := (Real.hasDerivAt_rpow_const (p:=γ/2) (Or.inl hr.1.ne')).const_mul (A/(γ/2))
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity : γ/2 ≠ 0)] at h'
    exact h.add h'
  refine ⟨A/(γ/2),monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    (fun r hr => (ht r hr).continuousAt.continuousWithinAt)
    (fun r hr => (ht r (interior_subset hr)).differentiableAt.differentiableWithinAt) ?_⟩
  intro r hr
  have hr' := interior_subset hr
  have h := pairing_bound hw hde hC hr' hψ.continuous hK
  rw [Real.norm_eq_abs,show -((2:ℕ):ℝ)-α-1 = -(((2:ℕ):ℝ)+α)-1 by ring] at h
  change 0 ≤ deriv F r
  rw [(ht r hr').deriv]
  exact neg_le_iff_add_nonneg.mp (abs_le.mp h).1

end LeanGeometry.QValued
