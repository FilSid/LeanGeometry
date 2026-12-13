module

public import LeanGeometry.Ilmanen1995.ChartShrinker
public import LeanGeometry.Ilmanen1995.MaterialParabolicRescaling
public import LeanGeometry.Huisken1990.Gaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The actual shrinker defect under parabolic zooms -/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set
open scoped ContDiff Pointwise Topology
open Huisken1990 (backwardGaussian)

variable {E : Type*} [NormedAddCommGroup E]

/-- In dimension two, the backward heat kernel transforms by the
reciprocal of the spatial area factor. -/
public theorem backwardGaussian_two_parabolic_time [NormedSpace ℝ E] (s : ℝ) {scale : ℝ} (hscale : 0 < scale)
    (t : ℝ) (ht : t < 0) (x : E) :
    backwardGaussian 2 0 (scale⁻¹ • x) t = scale ^ 2 * backwardGaussian 2 s x (s + scale ^ 2 * t) := by
  have hdim : -(((2 : ℕ) : ℝ) / 2) = -1 := by norm_num
  have htime : s - (s + scale ^ 2 * t) = scale ^ 2 * (-t) := by ring
  have ht' : t ≠ 0 := ht.ne
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hnorm : ‖scale⁻¹ • x‖ ^ 2 = (scale ^ 2)⁻¹ * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hscale), mul_pow, inv_pow]
  simp only [backwardGaussian, hdim, Real.rpow_neg_one, zero_sub, htime, hnorm]
  have hExp : -((scale ^ 2)⁻¹ * ‖x‖ ^ 2) / (4 * -t) =
      -‖x‖ ^ 2 / (4 * (scale ^ 2 * -t)) := by
    field_simp [hscale.ne', ht']
  have hP : (4 * Real.pi * -t)⁻¹ = scale ^ 2 * (4 * Real.pi * (scale ^ 2 * -t))⁻¹ := by
    field_simp [hscale.ne', ht', hπ]
  rw [hExp, hP, mul_assoc]

/-- A fixed strictly positive lower bound for the unit kernel on a compact
negative time window and a spatial ball. -/
@[expose] public noncomputable def backwardGaussianTwoLower (a b R : ℝ) : ℝ :=
  (4 * Real.pi * (-a))⁻¹ * Real.exp (-(R ^ 2) / (4 * (-b)))

/-- The kernel bound stays strictly positive at all finite radii. -/
public theorem backwardGaussianTwoLower_pos {a b : ℝ} (ha : a < 0) (R : ℝ) :
    0 < backwardGaussianTwoLower a b R := by
  have ha₀ : 0 < -a := neg_pos.mpr ha
  unfold backwardGaussianTwoLower
  exact mul_pos (inv_pos.mpr (by positivity)) (Real.exp_pos _)

/-- The lower bound is valid throughout the actual negative window and
on the closed ball, hence also on the open ball. -/
public theorem backwardGaussianTwoLower_le {a b t R : ℝ} (hb : b < 0)
    (ht : t ∈ Set.Icc a b) {x : E} (hx : ‖x‖ ≤ R) :
    backwardGaussianTwoLower a b R ≤ backwardGaussian 2 0 x t := by
  have hdim : -(((2 : ℕ) : ℝ) / 2) = -1 := by norm_num
  have hb₀ : 0 < -b := neg_pos.mpr hb
  have ht₀ : 0 < -t := neg_pos.mpr (ht.2.trans_lt hb)
  have ha₀ : 0 < -a := neg_pos.mpr (ht.1.trans_lt (ht.2.trans_lt hb))
  have h₁ : (4 * Real.pi * -a)⁻¹ ≤ (4 * Real.pi * -t)⁻¹ :=
    (inv_le_inv₀ (by positivity : 0 < 4 * Real.pi * -a)
      (by positivity : 0 < 4 * Real.pi * -t)).mpr
      (mul_le_mul_of_nonneg_left (neg_le_neg ht.1) (by positivity))
  have h₂ : ‖x‖ ^ 2 / (4 * -t) ≤ R ^ 2 / (4 * -b) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) hx 2) (by positivity)).trans
      (div_le_div_of_nonneg_left (sq_nonneg R) (by positivity)
        (mul_le_mul_of_nonneg_left (neg_le_neg ht.2) (by norm_num)))
  simp only [backwardGaussianTwoLower, backwardGaussian, hdim, Real.rpow_neg_one, zero_sub]
  exact mul_le_mul h₁ (Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg h₂))
    (Real.exp_pos _).le (by positivity)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Recentering the immersion and its spatial pole at zero changes
neither the normal displacement nor the mean curvature. -/
public theorem chartShrinkerResidual_center (τ : ℝ) (F : X → E) (e : Fin 2 → X)
    (y : E) (x : X) :
    chartShrinkerResidual τ (fun z ↦ F z-y) e 0 x = chartShrinkerResidual τ F e y x := by
  simp only [chartShrinkerResidual, chartMeanCurvatureVector_sub_const, chartNormalPosition,
    fderiv_sub_const, sub_zero]

/-- The mean curvature plus normal drift of the actual spatial chart at
zoom time `t` is the original defect multiplied by `scale`. -/
public theorem chartShrinkerResidual_parabolicMaterialPosition
    (y : E) (s : ℝ) {scale : ℝ} (hscale : 0 < scale) (t : ℝ)
    (F : ℝ × X → E) (e : Fin 2 → X) (x : X)
    (hImm : LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z ↦ F (s + scale ^ 2*t,z)) x (e i))) :
    chartShrinkerResidual (-t) (fun z ↦ parabolicMaterialPosition y s scale F (t,z)) e 0 x =
      scale • chartShrinkerResidual (s - (s + scale ^ 2*t)) (fun z ↦ F (s + scale ^ 2*t,z)) e y x := by
  let f (z : X) := F (s + scale ^ 2 * t, z)
  have hFrame : LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z ↦ f z-y) x (e i)) := by
    simpa only [fderiv_sub_const] using hImm
  have hτ : scale⁻¹ ^ 2 * (s - (s + scale ^ 2 * t)) = -t := by
    field_simp [hscale.ne']
    ring
  have h := chartShrinkerResidual_dilate (s - (s + scale ^ 2 * t)) (fun z ↦ f z-y) e 0 x hFrame
    (inv_ne_zero hscale.ne')
  change chartShrinkerResidual (-t) (scale⁻¹ • (fun z ↦ f z-y)) e 0 x =
    scale • chartShrinkerResidual (s - (s + scale ^ 2*t)) f e y x
  simpa only [hτ, inv_inv, smul_zero, chartShrinkerResidual_center] using h

end LeanGeometry.Ilmanen1995
