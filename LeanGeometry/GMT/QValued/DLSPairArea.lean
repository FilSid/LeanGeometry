module

public import LeanGeometry.GMT.QValued.DLSComplexTransfer

/-! # Area and reciprocal-distance estimates on the complex disk

The singular kernel is evaluated at the origin by the substitution
`z ↦ z²`. Translating the excess above one yields the sharp uniform
upper bound for centers anywhere in the plane.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric

local notation "𝔻" => (ball (0:ℂ) 1)

theorem dls_power_area {k : ℕ} (hk : 0 < k) :
    (∫ z in 𝔻, dlsPowerJac k z) = k * volume.real 𝔻 := by
  have h := dlsPowerJac_integral (g := fun _ => (1:ℝ)) hk
    (integrableOn_const measure_ball_lt_top.ne)
  simpa only [smul_eq_mul,mul_one,setIntegral_const] using h

private theorem reciprocal_zero :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) 𝔻 ∧
    (∫ z in 𝔻, ‖z‖⁻¹) = 2 * volume.real 𝔻 := by
  have he (s : Set ℂ) :
      (fun z : ℂ => dlsPowerJac 2 z • ‖z^2‖⁻¹) =ᵐ[volume.restrict s]
        (fun _ => (4:ℝ)) := by
    have h : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by
      simp [ae_iff]
    filter_upwards [ae_restrict_of_ae h] with z hz
    have hn := norm_ne_zero_iff.mpr hz
    rw [smul_eq_mul,dlsPowerJac,norm_mul,Complex.norm_natCast,norm_pow,norm_pow]
    norm_num
    field_simp
    ring
  have hi : IntegrableOn (fun z : ℂ => ‖z‖⁻¹) 𝔻 := by
    apply (dlsPowerJac_sector (0 : Fin 2) _).1.mpr
    exact (integrableOn_const (C := (4:ℝ)) (s := 𝔻) (μ := volume) measure_ball_lt_top.ne).mono_set
      (show dlsRootSector (0 : Fin 2) ⊆ 𝔻 from fun _ hz => hz.1.1) |>.congr (he _).symm
  have ht := dlsPowerJac_integral (by decide : 0 < 2) hi
  rw [integral_congr_ae (he 𝔻),setIntegral_const,smul_eq_mul,smul_eq_mul] at ht
  norm_num at ht
  exact ⟨hi,by linarith⟩

theorem dls_disk_reciprocal (c : ℂ) :
    IntegrableOn (fun z => ‖z-c‖⁻¹) 𝔻 ∧
    (∫ z in 𝔻, ‖z-c‖⁻¹) ≤ 2 * volume.real 𝔻 := by
  let v := (𝔻).indicator (fun z : ℂ => ‖z‖⁻¹ - 1)
  have h1 : IntegrableOn (fun _ => (1:ℝ)) 𝔻 :=
    integrableOn_const measure_ball_lt_top.ne
  have hv : Integrable v volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (reciprocal_zero.1.sub h1)
  have ht : Integrable (fun z => v (z-c)) volume :=
    (measurePreserving_sub_right volume c).integrable_comp_of_integrable hv
  have hp : 0 ≤ᵐ[volume] (fun z : ℂ => v (z-c)) := by
    have h : ∀ᵐ z : ℂ ∂volume, z ≠ c := by simp [ae_iff]
    filter_upwards [h] with z hz
    change 0 ≤ v (z-c)
    by_cases hm : z-c ∈ 𝔻
    · rw [show v (z-c) = ‖z-c‖⁻¹ - 1 from indicator_of_mem hm _,sub_nonneg,
        one_le_inv₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz))]
      exact (mem_ball_zero_iff.mp hm).le
    rw [show v (z-c) = 0 from indicator_of_notMem hm _]
  have hs (z : ℂ) : ‖z-c‖⁻¹ ≤ 1 + v (z-c) := by
    unfold v
    by_cases hm : z-c ∈ 𝔻
    · rw [indicator_of_mem hm]
      linarith
    rw [indicator_of_notMem hm,add_zero]
    exact inv_le_one_of_one_le₀ (le_of_not_gt (mt mem_ball_zero_iff.mpr hm))
  have hi : IntegrableOn (fun z : ℂ => ‖z-c‖⁻¹) 𝔻 := by
    refine (h1.add ht.integrableOn).mono' (by fun_prop) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖z-c‖⁻¹)]
    exact hs z
  refine ⟨hi,(integral_mono hi (h1.add ht.integrableOn) hs).trans ?_⟩
  have hu := setIntegral_le_integral (s := 𝔻) ht hp
  rw [integral_sub_right_eq_self (μ := volume) v c] at hu
  unfold v at hu
  rw [integral_indicator measurableSet_ball,integral_sub reciprocal_zero.1 h1,
    reciprocal_zero.2,setIntegral_const,smul_eq_mul] at hu
  simp only [Pi.add_apply]
  rw [integral_add h1 ht.integrableOn,setIntegral_const,smul_eq_mul]
  linarith

end LeanGeometry.QValued
