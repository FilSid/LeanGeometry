module

public import LeanGeometry.GMT.QValued.DLSIntrinsicPoincare
public import LeanGeometry.GMT.QValued.DLSAnnulus
public import LeanGeometry.GMT.QValued.DLSRadialEnergy
import LeanGeometry.GMT.QValued.DLSPoincareDomain
import LeanGeometry.GMT.QValued.DLSPoincareScalar
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Angular Poincaré inequality without a target embedding

Use the scalar Poincaré inequality on a fixed annulus, apply polar
coordinates to each distance probe, and combine via the finite-net
argument directly on the sphere.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace TauCeti
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {d n Q : ℕ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "𝒜" => dlsAnnulus (0:X) 1 2
local notation "μA" => volume.restrict (𝒜 : Set X)
local notation "Z" => Sym (Source n) Q

private theorem lp_sq {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {u : Y → ℝ}
    (hu : MemLp u 2 μ) : (eLpNorm u 2 μ).toReal^2 = ∫ y, u y^2 ∂μ := by
  rw [← Lp.norm_toLp u hu, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with y hy
  simp only [hy,Real.inner_apply,sq]

private theorem angular_gradient (hd : 2 ≤ d+1) {f : S → Z} {b : Fin (d+1) → S → ℝ}
    (hf : IsSphereSobolevBound 2 f b) :
    (eLpNorm (dlsGradientSize (fun j z => (dist z 0)⁻¹ * b j (dlsDirection (0:X) z)))
        2 μA).toReal ^ 2 =
      (∫ t in Ioo (1:ℝ) 2, t^d * (t⁻¹)^2) * ∫ θ : S, ∑ j, b j θ ^ 2 ∂σ := by
  have h : IsDLSShell (0:X) 1 2 𝒜 := IsDLSShell.annulus _ zero_le_one one_lt_two
  have hG := (hf.radial hd h (Or.inr one_pos)).memLp_gradientSize (Ω:=𝒜)
  rw [lp_sq hG,h.integral_spheres hG.integrable_sq,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht0 := zero_lt_one.trans ht.1
  simp only [dlsGradientSize,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [dls_direction_polar _ ht0,dls_dist_polar _ ht0.le,Nat.add_sub_cancel,mul_pow,
    ← Finset.mul_sum,integral_const_mul,mul_assoc]

/-- Intrinsic spherical Poincaré bound in terms of any common upper
bounds for the tangential derivatives, in every dimension from two. -/
theorem dls_intrinsic_angular_poincare (Q n : ℕ) (hd : 2 ≤ d+1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : S → Sym (Source n) Q) (b : Fin (d+1) → S → ℝ),
      IsSphereSobolevBound 2 g b →
      ∃ T, (∫ θ : S, matchingDist (g θ) T ^ 2 ∂σ) ≤ C * ∫ θ : S, ∑ j, b j θ ^ 2 ∂σ := by
  have hb : Bornology.IsBounded (𝒜 : Set X) := isBounded_ball.subset sdiff_subset
  let : Fact (1 ≤ ((2:ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨L,hL,hp⟩ := dls_scalar_poincare (Ω:=𝒜) hb (dls_annulus_connected hd _ one_pos one_lt_two)
    (dls_annulus_lipschitz _ one_pos one_lt_two).charts
    (p:=2) (q:=2) (by exact_mod_cast hd) (by norm_num) (sub_le_self _ (by positivity))
  obtain ⟨K,hK,hnet⟩ := dls_intrinsic_poincare_of_probes n Q
  let A := ∫ t in Ioo (1:ℝ) 2, t^d
  let B := ∫ t in Ioo (1:ℝ) 2, t^d * (t⁻¹)^2
  have hA : 0 < A := by
    unfold A
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le one_le_two,
      integral_pow,one_pow]
    exact div_pos (sub_pos.mpr (one_lt_pow₀ one_lt_two (Nat.succ_ne_zero _))) (by positivity)
  have hB : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo (fun t ht => by
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    positivity)
  refine ⟨K^2 * (L^2*B/A),by positivity,fun g b hg => ?_⟩
  let E := ∫ θ : S, ∑ j, b j θ ^ 2 ∂σ
  have hE : 0 ≤ E := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : IsDLSShell (0:X) 1 2 𝒜 := IsDLSShell.annulus _ zero_le_one one_lt_two
  have hG := hg.radial hd h (Or.inr one_pos)
  have htest (T : Sym (Source n) Q) : ∃ c : ℝ,
      lpNorm (fun θ => dist (g θ) T - c) 2 σ ≤ Real.sqrt (L^2*B/A * E) := by
    obtain ⟨w,hw,hw'⟩ := hG.lipschitz_w1p_estimate hb (LipschitzWith.dist_left T)
    obtain ⟨c,hc,hc'⟩ := hp w
    simp only [ENNReal.coe_ofNat] at hc hc'
    have he : (fun x => W1p.value w x - c) =ᵐ[μA] fun x => dist (g (dlsDirection 0 x)) T - c :=
      hw.mono (fun _ hx => congrArg (· - c) hx)
    rw [eLpNorm_congr_ae he] at hc'
    have h' := pow_le_pow_left₀ ENNReal.toReal_nonneg
      (hc'.trans (mul_le_mul_of_nonneg_left hw' hL)) 2
    have hi := hc.ae_eq he
    rw [lp_sq hi,h.integral_spheres hi.integrable_sq,mul_pow,angular_gradient hd hg] at h'
    refine ⟨c,Real.le_sqrt_of_sq_le ?_⟩
    have hj : MemLp (fun θ => dist (g θ) T - c) 2 σ := (hg.2 T).1.sub (memLp_const c)
    rw [← toReal_eLpNorm,lp_sq hj,div_mul_eq_mul_div,
      le_div_iff₀ hA,mul_comm _ A]
    refine le_trans ?_ (h'.trans_eq (by unfold E B; ring))
    unfold A
    rw [← integral_mul_const]
    apply le_of_eq
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    simp only [dls_direction_polar _ (zero_lt_one.trans ht.1),Nat.add_sub_cancel]
  obtain ⟨T,hT⟩ := hnet σ 2 one_le_two g (fun T => (hg.2 T).1)
    _ (Real.sqrt_nonneg _) htest
  rw [← toReal_eLpNorm] at hT
  have h' := pow_le_pow_left₀ ENNReal.toReal_nonneg hT 2
  rw [lp_sq (u:=fun θ => dist (g θ) T) (hg.2 T).1,mul_pow,Real.sq_sqrt (by positivity),← mul_assoc] at h'
  exact ⟨T,h'⟩

end LeanGeometry.QValued
