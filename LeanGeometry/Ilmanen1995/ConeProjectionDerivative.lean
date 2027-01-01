module

public import LeanGeometry.Ilmanen1995.Fenchel
import all LeanGeometry.Ilmanen1995.Fenchel
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! # Radial projection of a regular arc

Estimate the derivative of the angle between the radial direction and
the unit tangent. Inserting a factor k < 1 inside arccos avoids singular
derivatives at radial tangencies, with an explicit uniform error.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology NormedSpace
open scoped ContDiff InnerProductSpace

private theorem regular_angle_scalar {k c b v s : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hc : |c| ≤ 1) (hv : 0 ≤ v) (hs : 0 ≤ s)
    (hb : -(Real.sqrt (1-c^2) * v) ≤ b) :
    -(1 / Real.sqrt (1 - (k*c)^2)) * (k * (s*(1-c^2) + b)) ≤
      v - s * Real.sqrt (1-c^2) + s * Real.sqrt (1-k^2) := by
  let d := Real.sqrt (1-c^2)
  let D := Real.sqrt (1-(k*c)^2)
  let ε := Real.sqrt (1-k^2)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hε : 0 ≤ ε := Real.sqrt_nonneg _
  have hk0 := hk.1
  have hkc : |k*c| < 1 := by
    rw [abs_mul,abs_of_pos hk0]
    exact (mul_le_of_le_one_right hk0.le hc).trans_lt hk.2
  have hkc' : 0 < 1-(k*c)^2 := by nlinarith [sq_abs (k*c), abs_nonneg (k*c)]
  have hD : 0 < D := Real.sqrt_pos.mpr hkc'
  have hd2 : d^2 = 1-c^2 := Real.sq_sqrt (by nlinarith [sq_abs c, abs_nonneg c])
  have hε2 : ε^2 = 1-k^2 := Real.sq_sqrt (by nlinarith [hk.2])
  have hD2 : D^2 = (k*d)^2 + ε^2 := by
    rw [mul_pow,hd2,hε2,show D^2 = 1-(k*c)^2 from Real.sq_sqrt hkc'.le]
    ring
  have hkd : k*d ≤ D := by nlinarith
  have hsum : D - k*d ≤ ε := by
    rw [sub_le_iff_le_add]
    exact (sq_le_sq₀ hD.le (by positivity)).mp (by
      nlinarith only [hD2,mul_nonneg (mul_nonneg hk0.le hd) hε])
  have hdD : d ≤ D := by nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg ε),
    show D^2 = 1-(k*c)^2 from Real.sq_sqrt hkc'.le]
  have he := mul_le_mul hdD hsum (sub_nonneg.mpr hkd) hD.le
  change -(1/D) * (k*(s*(1-c^2)+b)) ≤ v - s*d + s*ε
  rw [← neg_div, div_mul_eq_mul_div, div_le_iff₀ hD, ← hd2]
  change -(d*v) ≤ b at hb
  linarith only [mul_le_mul_of_nonneg_left hb hk0.le,
    mul_le_mul_of_nonneg_right hkd hv,mul_le_mul_of_nonneg_left he hs]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Derivative of the spherical projection from x, in the oriented unit
tangent frame of the regular curve. -/
public theorem hasDerivAt_curve_radial_projection {γ : ℝ → E} {t : ℝ} {x : E}
    (hγ : DifferentiableAt ℝ γ t) (hx : γ t ≠ x) (hv : deriv γ t ≠ 0) :
    let T := normalize (deriv γ t)
    let u := normalize (γ t - x)
    HasDerivAt (fun z ↦ normalize (γ z - x))
      ((‖deriv γ t‖ / ‖γ t - x‖) • (T - ⟪u,T⟫_ℝ • u)) t := by
  intro T u
  let f := fun z ↦ γ z - x
  have hf : HasDerivAt f (deriv γ t) t := hγ.hasDerivAt.sub_const x
  have hr : 0 < ‖f t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hD : HasDerivAt (fun z ↦ ‖f z‖) (‖deriv γ t‖ * ⟪u,T⟫_ℝ) t := by
    have h := hf.norm_sq.sqrt (sq_pos_of_pos hr).ne'
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    convert h using 1
    change ‖deriv γ t‖ * ⟪normalize (f t),normalize (deriv γ t)⟫_ℝ = _
    rw [NormedSpace.normalize,NormedSpace.normalize,real_inner_smul_left,real_inner_smul_right]
    have hv' := norm_pos_iff.mpr hv
    field_simp
  have hd := (hD.inv hr.ne').smul hf
  have ht : ‖deriv γ t‖ • T = deriv γ t := norm_smul_normalize _
  change HasDerivAt (fun z ↦ ‖f z‖⁻¹ • f z)
    ((‖deriv γ t‖ / ‖f t‖) • (T - ⟪u,T⟫_ℝ • u)) t
  convert hd using 1
  change _ = ‖f t‖⁻¹ • deriv γ t + _ • f t
  conv_rhs => lhs; rhs; rw [← ht]
  change _ = _ + _ • (γ t - x)
  dsimp only [u, f, NormedSpace.normalize]
  module


/-- At a regular point the projected speed is the original speed divided
by distance, multiplied by the sine of the radial tangent angle. -/
public theorem norm_deriv_curve_radial_projection {γ : ℝ → E} {t : ℝ} {x : E}
    (hγ : DifferentiableAt ℝ γ t) (hx : γ t ≠ x) (hv : deriv γ t ≠ 0) :
    let T := normalize (deriv γ t)
    let u := normalize (γ t - x)
    ‖deriv (fun z ↦ normalize (γ z - x)) t‖ =
      (‖deriv γ t‖ / ‖γ t - x‖) * Real.sqrt (1 - ⟪u,T⟫_ℝ ^ 2) := by
  intro T u
  have hu : ‖u‖ = 1 := norm_normalize (sub_ne_zero.mpr hx)
  have hT : ‖T‖ = 1 := norm_normalize hv
  rw [(hasDerivAt_curve_radial_projection hγ hx hv).deriv, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  congr 1
  change ‖T - ⟪u,T⟫_ℝ • u‖ = _
  have hs : ‖T - ⟪u,T⟫_ℝ • u‖ ^ 2 = 1 - ⟪u,T⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm u T,norm_smul,
      hu,hT,Real.norm_eq_abs,mul_one,sq_abs]
    ring
  rw [← hs,Real.sqrt_sq (norm_nonneg _)]

/-- The angular derivative offsets the radial projection speed up to the
regularization error. The middle term is the speed of the unit tangent. -/
public theorem deriv_angle_add_radial_speed_le {γ : ℝ → E} {t : ℝ} {x : E}
    (hγ : ContDiffAt ℝ 2 γ t) (hx : γ t ≠ x) (hv : deriv γ t ≠ 0)
    {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    let T := fun z ↦ normalize (deriv γ z)
    let u := fun z ↦ normalize (γ z - x)
    let A := fun z ↦ Real.arccos (k * ⟪u z,T z⟫_ℝ)
    DifferentiableAt ℝ A t ∧ deriv A t ≤ ‖deriv T t‖ - ‖deriv u t‖ +
      Real.sqrt (1-k^2) * (‖deriv γ t‖ / ‖γ t - x‖) := by
  intro T u A
  let c := ⟪u t,T t⟫_ℝ
  let s := ‖deriv γ t‖ / ‖γ t - x‖
  have hu : ‖u t‖ = 1 := norm_normalize (sub_ne_zero.mpr hx)
  have hT : ‖T t‖ = 1 := norm_normalize hv
  have hc : |c| ≤ 1 := (abs_real_inner_le_norm (u t) (T t)).trans (by rw [hu,hT,one_mul])
  have hkc : |k*c| < 1 := by
    rw [abs_mul,abs_of_pos hk.1]
    exact (mul_le_of_le_one_right hk.1.le hc).trans_lt hk.2
  have hD : ContDiffAt ℝ 1 (deriv γ) t := hγ.derivWithin (by decide)
  have hTC : ContDiffAt ℝ 1 T t :=
    (((hD.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul hD)
  have hDT := (hTC.differentiableAt one_ne_zero).hasDerivAt
  have hDT' := inner_eq_zero_of_hasDerivAt_norm_one hDT
    ((hD.continuousAt.eventually_ne hv).mono fun _ hz ↦ norm_normalize hz)
  have hbound : -(Real.sqrt (1-c^2) * ‖deriv T t‖) ≤ ⟪u t,deriv T t⟫_ℝ := by
    let w := u t - c • T t
    have hw : ‖w‖^2 = 1-c^2 := by
      dsimp only [w,c]
      rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,hu,hT,Real.norm_eq_abs,
        mul_one,sq_abs]
      ring
    have he := abs_real_inner_le_norm w (deriv T t)
    rw [← hw,Real.sqrt_sq (norm_nonneg _)]
    have heq : ⟪w,deriv T t⟫_ℝ = ⟪u t,deriv T t⟫_ℝ := by
      rw [show w = _ from rfl,inner_sub_left,real_inner_smul_left,hDT',mul_zero,sub_zero]
    rw [← heq]
    exact (abs_le.mp he).1
  have hG := hγ.differentiableAt (by decide)
  have hU : HasDerivAt u (s • (T t - c • u t)) t := hasDerivAt_curve_radial_projection hG hx hv
  have hI : HasDerivAt (fun z ↦ k * ⟪u z,T z⟫_ℝ)
      (k * (s*(1-c^2) + ⟪u t,deriv T t⟫_ℝ)) t := by
    have hd := (HasDerivAt.inner ℝ hU hDT).const_mul k
    have heq : ⟪s • (T t - c • u t),T t⟫_ℝ = s*(1-c^2) := by
      rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hT]
      dsimp only [c]
      ring
    simpa only [heq, add_comm] using hd
  obtain ⟨hl,hr⟩ := abs_lt.mp hkc
  have hA' := (Real.hasDerivAt_arccos hl.ne' hr.ne).comp t hI
  have hA : HasDerivAt A (-(1 / Real.sqrt (1 - (k*c)^2)) *
      (k * (s*(1-c^2)+⟪u t,deriv T t⟫_ℝ))) t := hA'
  refine ⟨hA.differentiableAt,?_⟩
  have hnorm : ‖deriv u t‖ = s * Real.sqrt (1-c^2) :=
    norm_deriv_curve_radial_projection hG hx hv
  rw [hA.deriv,hnorm,mul_comm (Real.sqrt _)]
  exact regular_angle_scalar hk hc (norm_nonneg _) (show 0 ≤ s by unfold s; positivity) hbound

end LeanGeometry.Ilmanen1995
