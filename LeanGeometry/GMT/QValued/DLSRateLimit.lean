module

public import LeanGeometry.GMT.QValued.DLSRateMonotone
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Limits of rescaled pairings along blow-up sequences -/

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
variable {ρ : ℕ → ℝ}
local notation "E" => dlsRateEnergy f x α

/-- The normalized energy converges to the coefficient from (5.6). -/
theorem dls_rate_energy_limit (hR : 0 < R) (hγ : 0 < γ)
    (hb : ∀ r ∈ Ioo 0 R, DLSRateBounds f x α γ C H₀ (α*H₀) r) :
    Tendsto E 𝓝₊ (𝓝 (α*H₀)) := by
  have h : Tendsto (fun r : ℝ => α*H₀ + C*r^γ) 𝓝₊ (𝓝 (α*H₀)) := by
    simpa [Real.zero_rpow hγ.ne'] using!
      (((Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝₊ ≤ 𝓝 (0:ℝ))).const_mul C).const_add (α*H₀)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    exact sub_nonneg.mp (hb r hr).energy.1
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  exact (sub_le_iff_le_add'.mp (hb r hr).energy.2)

private theorem translate_test (u : X → ℝ) (hs : tsupport ψ ⊆ 𝔹) (hr : r ∈ Ioo 0 R) :
    (∫ y in ball x R, u y * ψ (r⁻¹ • (y-x))) =
      r^2 * ∫ y, u (x + r • y) * ψ y := by
  have hr' := hr.1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have h := Measure.integral_comp_smul_of_nonneg volume
      (fun y => u (x + r • y) * ψ y) r⁻¹ (hR := inv_nonneg.mpr hr'.le)
    rw [show Module.finrank ℝ X = 2 by simp [Source],inv_pow,inv_inv,smul_eq_mul] at h
    have ht := integral_sub_right_eq_self (μ:=volume) (fun y => u (x+y) * ψ (r⁻¹ • y)) x
    simp only [smul_inv_smul₀ hr'.ne'] at h
    simp only [add_sub_cancel] at ht
    exact ht.trans h
  intro y hy
  apply mul_eq_zero_of_right
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hz := mem_ball_zero_iff.mp (hs h)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr'.le),inv_mul_lt_iff₀ hr',mul_one] at hz
  exact hy (mem_ball.mpr ((dist_eq_norm _ _).trans_lt (hz.trans hr.2)))

theorem dls_rate_test_eq (hr : r ∈ Ioo 0 R) (hd : 0 < D r)
    (hφ : ∀ t : ℝ, 0 ≤ t → ∀ P, φ (dilate t P) = t * φ P) (hs : tsupport ψ ⊆ 𝔹) :
    T r = Real.sqrt (E r) * ∫ y, φ (dlsBlowup f x r y) * ψ y := by
  rw [dlsRateTest,translate_test _ hs hr]
  simp only [dlsBlowup,hφ _ (dlsBlowupScale_pos hr.1 hd).le,Function.comp_apply,
    mul_assoc,integral_const_mul]
  have hr' := hr.1
  have he : Real.sqrt (E r) = Real.sqrt (D r) / r^α := by
    rw [dlsRateEnergy,Real.sqrt_div hd.le,mul_comm (2:ℝ) α,Real.rpow_mul hr'.le,
      Real.rpow_two,Real.sqrt_sq (Real.rpow_nonneg hr'.le _)]
  rw [he,dlsBlowupScale]
  push_cast
  rw [sub_self,zero_div,Real.rpow_zero,Real.rpow_neg hr'.le,Real.rpow_add hr',Real.rpow_two]
  have hp := Real.sqrt_pos.mpr hd
  field_simp


private theorem integrable_test (hu : ContinuousOn u 𝔹)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ 𝔹) :
    Integrable (fun y => u y * ψ y) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) ?_).mp
  · exact ((hu.mono hs).mul hψ.continuousOn).integrableOn_compact hc
  exact fun y hy => subset_tsupport _ (show y ∈ Function.support ψ from fun hh =>
    hy (mul_eq_zero_of_right _ hh))

theorem dls_rate_test_limit (hR : 0 < R)
    (hc : ContinuousOn f (ball x R)) (hD : ∀ r ∈ Ioo 0 R, 0 < D r)
    (hγ : 0 < γ) (hb : ∀ r ∈ Ioo 0 R, DLSRateBounds f x α γ C H₀ (α*H₀) r)
    (hl : LipschitzWith 1 φ) (hφ : ∀ t : ℝ, 0 ≤ t → ∀ P, φ (dilate t P) = t * φ P)
    (hψ : Continuous ψ) (hs : tsupport ψ ⊆ 𝔹)
    (hρ : Tendsto ρ atTop 𝓝₊) (hg : Continuous g)
    (ht : TendstoLocallyUniformly (fun j => dlsBlowup f x (ρ j)) g atTop) :
    Tendsto (fun j => T (ρ j)) atTop (𝓝 (Real.sqrt (α*H₀) * ∫ y, φ (g y) * ψ y)) := by
  let U := fun j => dlsBlowup f x (ρ j)
  have hr := hρ.eventually (Ioo_mem_nhdsGT hR)
  have hts : HasCompactSupport ψ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (hs.trans ball_subset_closedBall)
  have ht' : TendstoUniformlyOn U g atTop (tsupport ψ) :=
    tendstoLocallyUniformly_iff_forall_isCompact.mp ht _ hts
  have hh : Tendsto (fun j => ∫ y, φ (U j y) * ψ y) atTop (𝓝 (∫ y, φ (g y) * ψ y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => (‖φ (g y)‖ + 1) * ‖ψ y‖)
    · filter_upwards [hr] with j hj
      have hU : ContinuousOn (U j) 𝔹 :=
        dlsBlowup_continuousOn hj.1 (hc.mono (ball_subset_ball (by simpa using hj.2.le)))
      exact (integrable_test (hl.continuous.comp_continuousOn hU) hψ hts hs).aestronglyMeasurable
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht' 1 one_pos] with j hj
      filter_upwards with y
      by_cases hy : y ∈ tsupport ψ
      · rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hd := hl.dist_le_mul (g y) (U j y)
        simp only [NNReal.coe_one,one_mul] at hd
        have h := abs_le.mp (abs_norm_sub_norm_le (φ (g y)) (φ (U j y)))
        rw [← dist_eq_norm] at h
        linarith only [h.1,hd,hj _ hy]
      simp [image_eq_zero_of_notMem_tsupport hy]
    · exact ((hl.continuous.comp hg).norm.add continuous_const |>.mul hψ.norm).integrable_of_hasCompactSupport
        hts.norm.mul_left
    filter_upwards with y
    have hy := (tendstoLocallyUniformly_iff_forall_isCompact.mp ht _ isCompact_singleton).tendsto_at
      (mem_singleton y)
    exact ((hl.continuous.tendsto _).comp hy).mul_const _
  apply Tendsto.congr' _ (((dls_rate_energy_limit hR hγ hb).comp hρ).sqrt.mul hh)
  filter_upwards [hr] with j hj
  exact (dls_rate_test_eq hj (hD _ hj) hφ hs).symm

private theorem monotone_compare {F : ℝ → ℝ} {a b : ℝ} {τ : ℕ → ℝ}
    (hR : 0 < R) (h : MonotoneOn F (Ioo 0 R)) (hρ : Tendsto ρ atTop 𝓝₊)
    (hτ : Tendsto τ atTop 𝓝₊)
    (ha : Tendsto (fun j => F (ρ j)) atTop (𝓝 a))
    (hb : Tendsto (fun j => F (τ j)) atTop (𝓝 b)) : a ≤ b := by
  apply ge_of_tendsto hb
  filter_upwards [hτ.eventually (Ioo_mem_nhdsGT hR)] with j hj
  apply le_of_tendsto ha
  filter_upwards [hρ.eventually (Ioo_mem_nhdsGT hj.1)] with i hi
  exact h ⟨hi.1,hi.2.trans hj.2⟩ hj hi.2.le

variable [NeZero n] [NeZero Q] {k : X → Sym (Source n) Q} {τ : ℕ → ℝ}

/-- Two limits agree on every short, positively homogeneous coordinate
on the unit disk. -/
theorem dls_rate_coordinate_unique
    (hm : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R)) (hR : 0 < R)
    (hD : ∀ r ∈ Ioo 0 R, 0 < D r) (ha : 0 < α) (hγ : 0 < γ) (hC : 0 < C)
    (hH : 0 < H₀) (hb : ∀ r ∈ Ioo 0 R, DLSRateBounds f x α γ C H₀ (α*H₀) r)
    (hl : LipschitzWith 1 φ) (hφ : ∀ t : ℝ, 0 ≤ t → ∀ P, φ (dilate t P) = t * φ P)
    (hρ : Tendsto ρ atTop 𝓝₊) (hg : Continuous g)
    (ht : TendstoLocallyUniformly (fun j => dlsBlowup f x (ρ j)) g atTop)
    (hτ : Tendsto τ atTop 𝓝₊) (hk : Continuous k)
    (ht' : TendstoLocallyUniformly (fun j => dlsBlowup f x (τ j)) k atTop) :
    EqOn (φ ∘ g) (φ ∘ k) 𝔹 := by
  have hg' := (hl.continuous.comp hg).continuousOn (s := 𝔹)
  have hk' := (hl.continuous.comp hk).continuousOn (s := 𝔹)
  have hz : ∀ᵐ z ∂volume, z ∈ 𝔹 → (φ ∘ g) z - (φ ∘ k) z = 0 := by
    apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hg'.sub hk').locallyIntegrableOn measurableSet_ball)
    intro ψ hψ hcp hs
    obtain ⟨A,hA⟩ := dls_rate_test_monotone hm hc hD ha hγ hC hb hl hφ hψ hs
    have hc₀ : Tendsto (fun t : ℝ => A*t^(γ/2)) 𝓝₊ (𝓝 0) := by
      have h : 0 < γ/2 := by positivity
      simpa [Real.zero_rpow h.ne'] using!
        (((Real.continuousAt_rpow_const 0 (γ/2) (Or.inr h.le)).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝₊ ≤ 𝓝 (0:ℝ))).const_mul A)
    have hgt := (dls_rate_test_limit hR hc hD hγ hb hl hφ hψ.continuous hs hρ hg ht).add
      (hc₀.comp hρ)
    have hkt := (dls_rate_test_limit hR hc hD hγ hb hl hφ hψ.continuous hs hτ hk ht').add
      (hc₀.comp hτ)
    rw [add_zero] at hgt hkt
    have heq : (∫ z, (φ ∘ g) z * ψ z) = ∫ z, (φ ∘ k) z * ψ z :=
      mul_left_cancel₀ (Real.sqrt_pos.mpr (mul_pos ha hH)).ne'
        (le_antisymm (monotone_compare hR hA hρ hτ hgt hkt)
          (monotone_compare hR hA hτ hρ hkt hgt))
    simp_rw [smul_eq_mul,Pi.sub_apply,show ∀ a b c : ℝ, a * (b - c) = b * a - c * a
      from fun a b c => by ring]
    rw [integral_sub (integrable_test hg' hψ.continuous hcp hs)
      (integrable_test hk' hψ.continuous hcp hs),heq,sub_self]
  have hae : (φ ∘ g) =ᵐ[volume.restrict 𝔹] (φ ∘ k) := (ae_restrict_iff' measurableSet_ball).mpr
    (hz.mono fun z h h' => sub_eq_zero.mp (h h'))
  exact Measure.eqOn_of_ae_eq hae hg' hk' (by rw [isOpen_ball.interior_eq]; exact subset_closure)

end LeanGeometry.QValued
