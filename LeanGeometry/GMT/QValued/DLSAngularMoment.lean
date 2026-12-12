module

public import LeanGeometry.GMT.QValued.DLSRadialExact
import LeanGeometry.GMT.QValued.DLSUniformPoincare
import LeanGeometry.GMT.QValued.DLSTheorem08
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # A higher moment for the angular Poincaré center

For the tail estimate in (3.37) any exponent strictly above two suffices.
We apply Poincaré on the solid unit ball to the zero-homogeneous extension.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

variable {d n Q : ℕ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Z" => Sym (Source n) Q
local notation "B" => (Opens.mk (ball (0:X) 1) isOpen_ball)

private theorem moment_power {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {u : Y → ℝ}
    {q : ℝ≥0} (hq : 0 < q) (hu : MemLp u q μ) :
    (∫ y, ‖u y‖ ^ (q:ℝ) ∂μ) = (eLpNorm u q μ).toReal ^ (q:ℝ) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [hu.eLpNorm_eq_integral_rpow_norm (by positivity) (by simp),ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (by positivity),Real.rpow_inv_rpow (by positivity) hq'.ne']

private theorem gradient_sq {v : X → Z} {F : ℝ} (hv : HasDirichletEnergy B v F)
    {b : Fin (d+1) → X → ℝ} (hb : IsLeastSobolevBound B 2 v b) :
    (eLpNorm (dlsGradientSize b) 2 (volume.restrict (B : Set X))).toReal^2 = F := by
  have h : HasDirichletEnergy B v (∫ y in (B : Set X), ∑ j, b j y ^ 2) :=
    ⟨hv.1,b,hb,rfl⟩
  rw [hv.unique h]
  have hg := hb.1.memLp_gradientSize (Ω := B)
  rw [← Lp.norm_toLp _ hg,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with y hy
  rw [hy,Real.inner_apply,← sq,dlsGradientSize,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

private theorem angular_transfer {u : S → ℝ}
    (hu : IntegrableOn (u ∘ dlsDirection (0:X)) (ball 0 1)) :
    Integrable u σ ∧ (∫ θ : S, u θ ∂σ) =
      ((d+1:ℕ):ℝ) * ∫ y in ball (0:X) 1, u (dlsDirection 0 y) := by
  have he (t : ℝ) (ht : 0 < t) :
      (fun θ : S => (u ∘ dlsDirection (0:X)) (0+t • θ.val)) = u := by
    funext θ
    rw [Function.comp_apply,dls_direction_polar _ ht]
  have : NeBot (ae (volume.restrict (Ioo (0:ℝ) 1))) :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp
      (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr zero_lt_one)).ne')
  obtain ⟨t,h,ht⟩ := ((dls_integrable_spheres hu).1.and
    (ae_restrict_mem measurableSet_Ioo)).exists
  rw [he t ht.1] at h
  refine ⟨h,?_⟩
  have heq : (∫ y in ball (0:X) 1, u (dlsDirection 0 y)) =
      (∫ r in Ioo (0:ℝ) 1, r^d) * ∫ θ : S, u θ ∂σ := by
    refine ((IsDLSShell.ball (0:X) one_pos).integral_spheres hu).trans ?_
    rw [← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    simp only [Function.comp_apply,dls_direction_polar _ hr.1,Nat.add_sub_cancel]
  rw [heq,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    integral_pow,one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.cast_add,Nat.cast_one]
  field_simp

theorem dls_angular_moment_uniform (hd : 3 ≤ d+1) (Q : ℕ) [NeZero Q] :
    ∃ p C : ℝ, 2 < p ∧ 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (u : S → Sym (Source n) Q) (G : ℝ),
      HasSphereDirichletEnergy 1 u G →
      ∃ T, Integrable (fun θ => matchingDist (u θ) T ^ p) σ ∧
        (∫ θ : S, matchingDist (u θ) T ^ p ∂σ) ≤ C * (Real.sqrt G)^p := by
  let q := dlsSobolevExponent (d+1) 2
  have hm : (2:ℝ≥0) < ↑(d+1:ℕ) := by exact_mod_cast (show 2 < d+1 by omega)
  obtain ⟨hq,hq'⟩ := dlsSobolevExponent_spec (by norm_num : (1:ℝ≥0) ≤ 2) hm
  have hp : (2:ℝ) < (q:ℝ) := by
    apply (inv_lt_inv₀ (by positivity) (by norm_num)).mp
    rw [← hq',NNReal.coe_ofNat]
    exact sub_lt_self _ (by positivity)
  obtain ⟨C,hC,h⟩ := dls_uniform_poincare Q hd hq (by simpa using hq'.le)
  let K := Real.sqrt (1 / (((d+1:ℕ):ℝ)-2))
  refine ⟨q,((d+1:ℕ):ℝ) * (C*K)^(q:ℝ),hp,by unfold K; positivity,fun n _ u G hu => ?_⟩
  have hr := hu.radial_exact hd 0
  obtain ⟨b,hb⟩ := hr.1.exists_least_bound isOpen_ball isBounded_ball
  have hd' : (2:ℝ) < ((d+1:ℕ):ℝ) := by exact_mod_cast (show 2 < d+1 by omega)
  have hsq := gradient_sq hr hb
  have heq := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq ENNReal.toReal_nonneg,Real.sqrt_mul (by positivity)] at heq
  have hw : ∃ T, MemLp (fun y => matchingDist (u (dlsDirection 0 y)) T) q
      (volume.restrict (ball (0:X) 1)) ∧
      (eLpNorm (fun y => matchingDist (u (dlsDirection 0 y)) T) q
        (volume.restrict (ball (0:X) 1))).toReal ≤ C * (K * Real.sqrt G) := by
    rcases (hu.nonneg zero_le_one).eq_or_lt with hz|hg
    · obtain ⟨D,_,hD⟩ := dls_poincare_domain (U := B) Q n isBounded_ball
        ((convex_ball (0:X) 1).isConnected (nonempty_ball.mpr one_pos))
        (IsDLSLipschitzDomain.ball (n := d) 0 1) (by norm_num : (1:ℝ≥0) ≤ 2)
        hm.le hq hq'.le
      simp only [ENNReal.coe_ofNat] at hD
      obtain ⟨T,hT,hE⟩ := hD (u ∘ dlsDirection 0) b hb.1
      rw [heq,← hz,Real.sqrt_zero,mul_zero,mul_zero] at hE
      rw [← hz,Real.sqrt_zero,mul_zero,mul_zero]
      exact ⟨T,hT,hE⟩
    exact h n _ b _ (by unfold K; positivity) hr.1 hb heq.le
  obtain ⟨T,hT,hE⟩ := hw
  have hnn : ∀ θ, 0 ≤ matchingDist (u θ) T := fun θ => dist_nonneg (x:=u θ) (y:=T)
  have ht := hT.integrable_norm_rpow (by positivity) (by simp)
  have ht' := moment_power (zero_lt_one.trans_le hq) hT
  simp only [Real.norm_eq_abs,abs_of_nonneg (hnn _),ENNReal.coe_toReal] at ht ht'
  obtain ⟨hi,he⟩ := angular_transfer (u := fun θ => matchingDist (u θ) T ^ (q:ℝ)) ht
  refine ⟨T,hi,?_⟩
  rw [← mul_assoc] at hE
  rw [he]
  erw [ht']
  rw [mul_assoc _ ((C*K)^(q:ℝ)),← Real.mul_rpow (by unfold K; positivity)
    (Real.sqrt_nonneg G)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg hE
    (by positivity)) (by positivity)

theorem dls_angular_moment (hd : 3 ≤ d+1) (Q n : ℕ) [NeZero Q] [NeZero n] :
    ∃ p C : ℝ, 2 < p ∧ 0 ≤ C ∧ ∀ (u : S → Sym (Source n) Q) (G : ℝ),
      HasSphereDirichletEnergy 1 u G →
      ∃ T, Integrable (fun θ => matchingDist (u θ) T ^ p) σ ∧
        (∫ θ : S, matchingDist (u θ) T ^ p ∂σ) ≤ C * (Real.sqrt G)^p := by
  obtain ⟨p,C,hp,hC,h⟩ := dls_angular_moment_uniform hd Q
  exact ⟨p,C,hp,hC,h n⟩

end LeanGeometry.QValued
