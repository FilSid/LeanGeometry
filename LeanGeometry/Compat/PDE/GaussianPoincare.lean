/-
Adapted by LeanGeometry from the statements and conventions of EllipticRegularityLean
by Scott Armstrong, Tuomo Kuusi and Amélie Loher, Apache-2.0.
Source 1e29da02bcc6e3c2359a5b8e0559e76d02ec4002. See docs/elliptic-integration.md
for the original paths, proof changes and compatibility limits.
-/
module

public import LeanGeometry.Compat.PDE.Gradient
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Gaussian.Poincare
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Gaussian Poincaré at arbitrary positive time

Retain the coordinates, gradient, heat kernel and interface of EllipticRegularityLean
at 1e29da02. The proof applies Tau Ceti's variance estimate to a dilation of the
input and transfers all three integrals by the same change of variables.
-/

@[expose] public section

namespace PDE

open MeasureTheory

namespace GaussianPoincare

/-- Heat kernel with coordinate variance `2 * t`. -/
noncomputable def heat (d : ℕ) (t : ℝ) (x : Vec d) : ℝ :=
  (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-vecNormSq x / (4 * t))

open ProbabilityTheory TauCeti.Probability

variable {d : ℕ} {t : ℝ}

private theorem density_dilation (ht : 0 < t) (x : Vec d) :
    ∏ i, gaussianPDFReal 0 1 (x i) =
      Real.sqrt (2 * t) ^ d * heat d t (Real.sqrt (2 * t) • x) := by
  have ha : 0 < Real.sqrt (2 * t) := by positivity
  have hc : Real.sqrt (2 * t) ^ d * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
    rw [show 4 * Real.pi * t = 2 * t * (2 * Real.pi) by ring,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.inv_sqrt_pow_eq_rpow (show 0 ≤ 2 * t by positivity), inv_pow,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]
  have hs : vecNormSq (Real.sqrt (2 * t) • x) = (2 * t) * ∑ i, x i ^ 2 := by
    rw [vecNormSq_smul, Real.sq_sqrt (by positivity), vecNormSq_eq_sum_sq]
  rw [prod_gaussianPDFReal_zero_one, Fintype.card_fin, heat, ← mul_assoc, hc, hs]
  congr 2
  field_simp
  ring

private theorem integral_dilation (ht : 0 < t) (F : Vec d → ℝ) :
    (∫ x, F (Real.sqrt (2 * t) • x) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1)) =
      ∫ x, F x * heat d t x := by
  let a := Real.sqrt (2 * t)
  have ha : 0 < a := by unfold a; positivity
  rw [pi_gaussianReal_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (measurable_prod_gaussianPDFReal _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x : Vec d, a ^ d * (F (a • x) * heat d t (a • x)) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (prod_gaussianPDFReal_pos _ x).le, smul_eq_mul,
        density_dilation ht]
      unfold a
      ring
    _ = ∫ x, F x * heat d t x := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
        (fun x => F x * heat d t x) a (hR := ha.le), smul_eq_mul]
      simp only [Vec, Module.finrank_pi, Fintype.card_fin]
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]

theorem exp_neg_mul_vecNormSq_eq_prod (b : ℝ) (x : Vec d) :
    Real.exp (-b * vecNormSq x) = ∏ i, Real.exp (-b * x i ^ 2) := by
  simp only [← Real.exp_sum, ← Finset.mul_sum, vecNormSq_eq_sum_sq]

theorem integrable_exp_neg_mul_vecNormSq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Vec d => Real.exp (-b * vecNormSq x)) := by
  simp_rw [exp_neg_mul_vecNormSq_eq_prod]
  apply Integrable.fintype_prod (f := fun _ (x : ℝ) => Real.exp (-b * x ^ 2))
  exact fun _ => integrable_exp_neg_mul_sq hb

theorem integral_exp_neg_mul_vecNormSq (b : ℝ) :
    ∫ x : Vec d, Real.exp (-b * vecNormSq x) = Real.sqrt (Real.pi / b) ^ d := by
  simp_rw [exp_neg_mul_vecNormSq_eq_prod]
  rw [integral_fintype_prod_volume_eq_prod (fun _ (x : ℝ) => Real.exp (-b * x ^ 2))]
  simp only [integral_gaussian, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem heat_eq_mul_exp (t : ℝ) (x : Vec d) :
    heat d t x = (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / (4 * t)) * vecNormSq x) := by
  unfold heat
  ring_nf

theorem heat_nonneg {t : ℝ} (ht : 0 < t) (x : Vec d) : 0 ≤ heat d t x :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

theorem continuous_heat (t : ℝ) : Continuous (heat d t) := by
  unfold heat vecNormSq vecDot
  fun_prop

/-- Unit mass follows by transporting the expectation of the constant one. -/
theorem integral_heat {t : ℝ} (ht : 0 < t) : ∫ x : Vec d, heat d t x = 1 := by
  simpa using (integral_dilation ht (fun _ : Vec d => (1 : ℝ))).symm

theorem integrable_heat {t : ℝ} (ht : 0 < t) : Integrable (heat d t : Vec d → ℝ) := by
  by_contra h
  exact one_ne_zero ((integral_heat (d := d) ht).symm.trans (integral_undef h))

-- Keep the coordinate bounds independent of the original rotation argument.
theorem norm_basisVec_le (i : Fin d) : ‖(basisVec i : Vec d)‖ ≤ 1 :=
  (norm_le_vecEuclideanNorm _).trans (vecEuclideanNorm_basisVec i).le

theorem contDiff_one_of_top {u : Vec d → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) : ContDiff ℝ 1 u :=
  hu.of_le (by simp)

theorem exists_bounds {u : Vec d → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ (∀ x, |u x| ≤ M) ∧ (∀ x, ‖fderiv ℝ u x‖ ≤ L) := by
  obtain ⟨M, hm⟩ := hc.exists_bound_of_continuous hu.continuous
  obtain ⟨L, hl⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    ((contDiff_one_of_top hu).continuous_fderiv one_ne_zero)
  exact ⟨M, L, (norm_nonneg _).trans (hm 0), (norm_nonneg _).trans (hl 0),
    fun x => (Real.norm_eq_abs _).symm.le.trans (hm x), hl⟩

theorem abs_classicalGradient_le {u : Vec d → ℝ} {L : ℝ} (hL : ∀ x, ‖fderiv ℝ u x‖ ≤ L)
    (x : Vec d) (i : Fin d) : |classicalGradient u x i| ≤ L := by
  have h := (fderiv ℝ u x).le_opNorm (basisVec i)
  rw [Real.norm_eq_abs] at h
  exact h.trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_basisVec_le i)).trans (hL x))

theorem continuous_classicalGradient_apply {u : Vec d → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (i : Fin d) : Continuous fun x => classicalGradient u x i :=
  continuous_pi_iff.mp (PDE.ContDiff.continuous_classicalGradient (contDiff_one_of_top hu)) i

theorem bound_vecNormSq_gradient {u : Vec d → ℝ} {L : ℝ} (hL : ∀ x, ‖fderiv ℝ u x‖ ≤ L)
    (x : Vec d) : vecNormSq (classicalGradient u x) ≤ d * L ^ 2 := by
  have h : ‖classicalGradient u x‖ ≤ L :=
    (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hL x))).mpr fun i =>
      (Real.norm_eq_abs _).le.trans (abs_classicalGradient_le hL x i)
  exact (vecNormSq_le_natCast_mul_norm_sq _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (Nat.cast_nonneg d))

theorem norm_le_one_add_vecNormSq (x : Vec d) : ‖x‖ ≤ 1 + vecNormSq x := by
  apply (norm_le_vecEuclideanNorm _).trans
  nlinarith [sq_nonneg (vecEuclideanNorm x - 1/2), vecEuclideanNorm_sq x]

theorem vecDot_smul_right (x a : Vec d) (r : ℝ) : vecDot x (r • a) = r * vecDot x a := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm r]

theorem vecNormSq_add_smul (x a : Vec d) (τ : ℝ) :
    vecNormSq (x + τ • a) = vecNormSq x + 2 * τ * vecDot x a + τ ^ 2 * vecNormSq a := by
  rw [vecNormSq_add_expand, vecNormSq_smul, vecDot_smul_right, mul_assoc]

private theorem compact_poincare {f : Vec d → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    let μ := Measure.pi fun _ : Fin d => gaussianReal 0 1
    (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, vecNormSq (classicalGradient f x) ∂μ := by
  intro μ
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hf.continuous
  have hfd := hf.continuous_fderiv one_ne_zero
  obtain ⟨B, hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hfd
  have hD (x : Vec d) (i : Fin d) : |fderiv ℝ f x (Pi.single i 1)| ≤ B := by
    exact abs_classicalGradient_le hB x i
  have hmem : MemLp f 2 μ :=
    MemLp.of_bound hf.continuous.aestronglyMeasurable A (ae_of_all _ hA)
  have hsq (i : Fin d) : Integrable (fun x => fderiv ℝ f x (Pi.single i 1) ^ 2) μ := by
    refine Integrable.of_bound ((hfd.clm_apply continuous_const).pow 2).aestronglyMeasurable
      (B ^ 2) (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hD x i) 2
  have h := variance_le_sum_integral_fderiv_sq_pi hf
    ⟨A, fun x => by simpa only [Real.norm_eq_abs] using hA x⟩ ⟨B, hD⟩
  rw [variance_eq_sub hmem, ← integral_finsetSum _ (fun i _ => hsq i)] at h
  simpa only [Pi.pow_apply, vecNormSq_eq_sum_sq, classicalGradient, basisVec] using h

/-- Gaussian Poincaré with the original heat-kernel normalization and all coordinate derivatives. -/
theorem gaussian_poincare_full (d : ℕ) (hd : 1 ≤ d) (t : ℝ) (ht : 0 < t) (u : Vec d → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u) :
    (∫ x, u x ^ 2 * ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-vecNormSq x / (4 * t)))) -
        (∫ x, u x * ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-vecNormSq x / (4 * t)))) ^ 2 ≤
      2 * t * ∫ x, vecEuclideanNorm (classicalGradient u x) ^ 2 *
        ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-vecNormSq x / (4 * t))) := by
  have _ := hd
  let a := Real.sqrt (2 * t)
  have ha : 0 < a := by unfold a; positivity
  let e : Vec d →L[ℝ] Vec d := a • ContinuousLinearMap.id ℝ (Vec d)
  let f := u ∘ e
  have hu' := contDiff_one_of_top hu
  have hf : ContDiff ℝ 1 f := hu'.comp e.contDiff
  have hc' : HasCompactSupport f := hc.comp_homeomorph (Homeomorph.smulOfNeZero a ha.ne')
  have energy (x : Vec d) :
      vecNormSq (classicalGradient f x) =
        2 * t * vecEuclideanNorm (classicalGradient u (a • x)) ^ 2 := by
    have hdf : fderiv ℝ f x = (fderiv ℝ u (e x)).comp e :=
      (((hu'.differentiable one_ne_zero) (e x)).hasFDerivAt.comp x e.hasFDerivAt).fderiv
    have grad : classicalGradient f x = a • classicalGradient u (a • x) := by
      ext i
      simp only [classicalGradient_apply, hdf, ContinuousLinearMap.comp_apply,
        e, smul_apply, ContinuousLinearMap.id_apply, map_smul, Pi.smul_apply]
    rw [grad, vecNormSq_smul, vecEuclideanNorm_sq, Real.sq_sqrt (by positivity)]
  have h := compact_poincare hf hc'
  simp only [energy, show ∀ x, f x = u (a • x) from fun _ => rfl] at h
  rw [integral_const_mul, integral_dilation ht (fun x => u x ^ 2),
    integral_dilation ht u, integral_dilation ht (fun x => vecEuclideanNorm (classicalGradient u x) ^ 2)] at h
  exact h

end GaussianPoincare
end PDE
