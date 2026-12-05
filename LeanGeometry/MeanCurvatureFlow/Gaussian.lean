module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The Gaussian weights in Huisken's monotonicity formula

Huisken (1990), pp. 288–289. The dimension `n` is the dimension of the moving
hypersurface. The pathwise calculation of the derivative is valid in any real
inner product space. The geometric evolution of area and the first variation
of a closed hypersurface are separate inputs to the integral calculation.
-/

namespace LeanGeometry.Huisken1990

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E]

/-- The backward Gaussian weight centered at `(0, t₀)` on p. 288, used for `t < t₀`. -/
@[expose] public noncomputable def backwardGaussian (n : ℕ) (t₀ : ℝ) (x : E) (t : ℝ) : ℝ :=
  (4 * Real.pi * (t₀ - t)) ^ (-((n : ℝ) / 2)) * Real.exp (-‖x‖ ^ 2 / (4 * (t₀ - t)))

/-- The time-independent weight before Corollary 3.2, p. 289. -/
@[expose] public noncomputable def rescaledGaussian (x : E) : ℝ := Real.exp (-‖x‖ ^ 2 / 2)

public theorem backwardGaussian_pos (n : ℕ) {t₀ t : ℝ} (ht : t < t₀) (x : E) :
    0 < backwardGaussian n t₀ x t := by
  unfold backwardGaussian
  exact mul_pos (Real.rpow_pos_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (sub_pos.mpr ht)) _) (Real.exp_pos _)

public theorem rescaledGaussian_pos (x : E) : 0 < rescaledGaussian x := Real.exp_pos _

variable [InnerProductSpace ℝ E]

/-- The exponent in the backward kernel is the rescaled Gaussian exponent at `x / √(2τ)`. -/
public theorem backwardGaussian_eq_rescaled (n : ℕ) {t₀ t : ℝ} (ht : t < t₀) (x : E) :
    backwardGaussian n t₀ x t = (4 * Real.pi * (t₀ - t)) ^ (-((n : ℝ) / 2)) *
      rescaledGaussian ((Real.sqrt (2 * (t₀ - t)))⁻¹ • x) := by
  simp only [backwardGaussian, rescaledGaussian, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
    Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr ht.le))]
  congr 2
  field_simp [sub_ne_zero.mpr ht.ne']
  ring

/-- The material derivative of the backward kernel along a particle path of velocity `V`. -/
public theorem hasDerivAt_backwardGaussian_path (n : ℕ) {t₀ t : ℝ} (ht : t < t₀)
    {F : ℝ → E} {V : E} (hF : HasDerivAt F V t) :
    HasDerivAt (fun u => backwardGaussian n t₀ (F u) u)
      (backwardGaussian n t₀ (F t) t * ((n : ℝ) / (2 * (t₀ - t)) -
        ⟪F t, V⟫_ℝ / (2 * (t₀ - t)) - ‖F t‖ ^ 2 / (4 * (t₀ - t) ^ 2))) t := by
  have hτ : HasDerivAt (fun u : ℝ => t₀ - u) (-1) t := (hasDerivAt_id' t).const_sub t₀
  have ht' := (sub_pos.mpr ht).ne'
  have hpos : 0 < 4 * Real.pi * (t₀ - t) := mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (sub_pos.mpr ht)
  have ha := (hτ.const_mul (4 * Real.pi)).rpow_const (p := -((n : ℝ) / 2)) (Or.inl hpos.ne')
  have hb := (hF.norm_sq.neg.fun_div (hτ.const_mul 4) (mul_ne_zero (by norm_num) ht')).exp
  apply (ha.mul hb).congr_deriv
  dsimp [backwardGaussian]
  rw [Real.rpow_sub_one hpos.ne']
  field_simp [ht', Real.pi_pos.ne']
  ring

/-- The pointwise Gaussian-weighted area variation when the local area factor varies by
`-‖V‖² J`, as used in the first displayed calculation on p. 289. -/
public theorem hasDerivAt_backwardGaussian_mul_area (n : ℕ) {t₀ t : ℝ} (ht : t < t₀)
    {F : ℝ → E} {V : E} (hF : HasDerivAt F V t) {J : ℝ → ℝ}
    (hJ : HasDerivAt J (-(‖V‖ ^ 2) * J t) t) :
    HasDerivAt (fun u => backwardGaussian n t₀ (F u) u * J u)
      (backwardGaussian n t₀ (F t) t * J t * ((n : ℝ) / (2 * (t₀ - t)) -
        ⟪F t, V⟫_ℝ / (2 * (t₀ - t)) - ‖F t‖ ^ 2 / (4 * (t₀ - t) ^ 2) - ‖V‖ ^ 2)) t := by
  apply ((hasDerivAt_backwardGaussian_path n ht hF).mul hJ).congr_deriv
  ring

/-- Spatial derivative of the backward weight, used when computing its tangential divergence. -/
public theorem hasFDerivAt_backwardGaussian_space (n : ℕ) (t₀ t : ℝ) (x : E) :
    HasFDerivAt (fun y => backwardGaussian n t₀ y t)
      ((-backwardGaussian n t₀ x t / (2 * (t₀ - t))) • innerSL ℝ x) x := by
  simp only [backwardGaussian, div_eq_mul_inv]
  apply (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg.mul_const _).exp.const_mul _).congr_fderiv
  ext v
  simp [smul_smul, smul_eq_mul, mul_inv_rev]

  ring

/-- Under the dilation by `1 / √(2τ)`, the weighted area density transforms by the
constant `(2π)^(-n/2)` when the area factor `J` is multiplied by `(2τ)^(-n/2)`. -/
public theorem backwardGaussian_mul_area_eq_rescaled (n : ℕ) {t₀ t : ℝ} (ht : t < t₀)
    (x : E) (J : ℝ) :
    backwardGaussian n t₀ x t * J = (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
      (rescaledGaussian ((Real.sqrt (2 * (t₀ - t)))⁻¹ • x) *
        ((2 * (t₀ - t)) ^ (-((n : ℝ) / 2)) * J)) := by
  rw [backwardGaussian_eq_rescaled n ht x, show 4 * Real.pi * (t₀ - t) =
    (2 * Real.pi) * (2 * (t₀ - t)) by ring,
    Real.mul_rpow (mul_nonneg (by norm_num) Real.pi_pos.le)
      (mul_nonneg (by norm_num) (sub_pos.mpr ht).le)]
  ring

/-- The squared shrinker defect with the position and curvature vectors rescaled by
reciprocal factors. The factor `2τ` also converts derivatives in `t` to derivatives in `s`. -/
public theorem rescaled_shrinkerDefect_sq {τ : ℝ} (hτ : 0 < τ) (H xNormal : E) :
    ‖Real.sqrt (2 * τ) • H + (Real.sqrt (2 * τ))⁻¹ • xNormal‖ ^ 2 =
      2 * τ * ‖H + (2 * τ)⁻¹ • xNormal‖ ^ 2 := by
  have hτ' : 0 < 2 * τ := mul_pos (by norm_num) hτ
  have hs : Real.sqrt (2 * τ) * (2 * τ)⁻¹ = (Real.sqrt (2 * τ))⁻¹ := by
    field_simp [hτ'.ne', (Real.sqrt_pos.mpr hτ').ne']
    nlinarith [Real.sq_sqrt hτ'.le]
  rw [← hs, ← smul_smul, ← smul_add, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hτ'.le]

/-- The derivative of the rescaled weight along any particle path. -/
public theorem hasDerivAt_rescaledGaussian_path {s : ℝ} {F : ℝ → E} {V : E}
    (hF : HasDerivAt F V s) : HasDerivAt (fun u => rescaledGaussian (F u))
      (-rescaledGaussian (F s) * ⟪F s, V⟫_ℝ) s := by
  apply (hF.norm_sq.neg.div_const 2).exp.congr_deriv
  dsimp [rescaledGaussian]
  ring

/-- The pointwise derivative corresponding to `∂ₛF̃ = H̃ + F̃` and `∂ₛJ = (n - ‖H̃‖²)J`
in the proof of Corollary 3.2. -/
public theorem hasDerivAt_rescaledGaussian_mul_area (n : ℕ) {s : ℝ} {F : ℝ → E} {H : E}
    (hF : HasDerivAt F (H + F s) s) {J : ℝ → ℝ}
    (hJ : HasDerivAt J (((n : ℝ) - ‖H‖ ^ 2) * J s) s) :
    HasDerivAt (fun u => rescaledGaussian (F u) * J u) (rescaledGaussian (F s) * J s *
      ((n : ℝ) - ‖H‖ ^ 2 - ⟪F s, H⟫_ℝ - ‖F s‖ ^ 2)) s := by
  apply ((hasDerivAt_rescaledGaussian_path hF).mul hJ).congr_deriv
  rw [inner_add_right, real_inner_self_eq_norm_sq]
  ring

/-- The spatial differential of the rescaled weight before Corollary 3.2. -/
public theorem hasFDerivAt_rescaledGaussian (x : E) : HasFDerivAt rescaledGaussian
    ((-rescaledGaussian x) • innerSL ℝ x) x := by
  simp only [rescaledGaussian, div_eq_mul_inv]
  apply (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg.mul_const _).exp).congr_fderiv
  ext v
  simp [smul_smul, smul_eq_mul]
  ring

end LeanGeometry.Huisken1990
