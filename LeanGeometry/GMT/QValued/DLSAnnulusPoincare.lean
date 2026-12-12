module

public import LeanGeometry.GMT.QValued.DLSAnnulus
public import LeanGeometry.GMT.QValued.DLSRadialEnergy
import LeanGeometry.GMT.QValued.DLSPoincareDomain
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Poincaré inequality in the projected frame of the sphere

Apply the Euclidean Poincaré inequality on a fixed connected annulus
to the radial extension and disintegrate both sides.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal NNReal

private theorem eLpNorm_sq {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {u : Y → ℝ}
    (hu : MemLp u 2 μ) : (eLpNorm u 2 μ).toReal^2 = ∫ y, u y^2 ∂μ := by
  rw [← Lp.norm_toLp u hu, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with y hy
  simp only [hy,Real.inner_apply,sq]

private theorem weighted_pos (m : ℕ) : 0 < ∫ t in Ioo (1:ℝ) 2, t^m := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le one_le_two,
    integral_pow,one_pow]
  exact div_pos (sub_pos.mpr (one_lt_pow₀ one_lt_two (Nat.succ_ne_zero _))) (by positivity)

variable {d : ℕ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "𝒜" => dlsAnnulus (0:X) 1 2

/-- The angular Poincaré estimate for the extrinsic interpolation argument.
The constant works uniformly over all data and all choices of common upper bounds. -/
theorem dls_angular_poincare (Q n : ℕ) [NeZero Q] [NeZero n] (hd : 2 ≤ d+1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : S → Sym (Source n) Q) (b : Fin (d+1) → S → ℝ),
      IsSphereSobolevBound 2 g b →
      ∃ T, (∫ θ : S, matchingDist (g θ) T ^ 2 ∂σ) ≤ C * ∫ θ : S, ∑ j, b j θ ^ 2 ∂σ := by
  have hb : Bornology.IsBounded (𝒜 : Set X) := isBounded_ball.subset sdiff_subset
  obtain ⟨C,_,hC⟩ := dls_poincare_domain (U := 𝒜) Q n hb
    (dls_annulus_connected hd _ one_pos one_lt_two) (dls_annulus_lipschitz _ one_pos one_lt_two)
    (r := 2) (q := 2) (by norm_num) (by exact_mod_cast hd) (by norm_num)
    (sub_le_self _ (by positivity))
  let A := ∫ t in Ioo (1:ℝ) 2, t^d
  let B := ∫ t in Ioo (1:ℝ) 2, t^d * (t⁻¹)^2
  have hA : 0 < A := weighted_pos d
  have hB : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo (fun t ht => by
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    positivity)
  refine ⟨C^2 * B / A, by positivity, fun g b hg => ?_⟩
  have h : IsDLSShell (0:X) 1 2 𝒜 := IsDLSShell.annulus _ zero_le_one one_lt_two
  have hG := hg.radial hd h (Or.inr one_pos)
  simp only [ENNReal.coe_ofNat] at hC
  obtain ⟨T,hT,hE⟩ := hC _ _ hG
  refine ⟨T,?_⟩
  have hE' := pow_le_pow_left₀ ENNReal.toReal_nonneg hE 2
  rw [mul_pow,eLpNorm_sq hT,eLpNorm_sq (hG.memLp_gradientSize (Ω := 𝒜))] at hE'
  have hleft : (∫ y in (𝒜 : Set X), matchingDist (g (dlsDirection 0 y)) T ^ 2) =
      A * ∫ θ : S, matchingDist (g θ) T ^ 2 ∂σ := by
    refine (h.integral_spheres hT.integrable_sq).trans ?_
    rw [← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    simp only [Function.comp_apply,dls_direction_polar _ (zero_lt_one.trans ht.1),
      Nat.add_sub_cancel]
  have hright : (∫ y in (𝒜 : Set X), dlsGradientSize
      (fun j z => (dist z 0)⁻¹ * b j (dlsDirection 0 z)) y ^ 2) =
      B * ∫ θ : S, ∑ j, b j θ ^ 2 ∂σ := by
    rw [h.integral_spheres (hG.memLp_gradientSize (Ω := 𝒜)).integrable_sq]
    unfold B
    rw [← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have ht0 := zero_lt_one.trans ht.1
    simp only [dlsGradientSize,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    simp only [dls_direction_polar _ ht0,dls_dist_polar _ ht0.le, Nat.add_sub_cancel,mul_pow,
      ← Finset.mul_sum,integral_const_mul,mul_assoc]
  simp only [Function.comp_apply] at hE'
  rw [hleft,hright] at hE'
  rw [div_mul_eq_mul_div,le_div_iff₀ hA,mul_comm _ A,mul_assoc]
  exact hE'

end LeanGeometry.QValued
