module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # A prescribed-radius second-mode estimate for Ilmanen (1995), p. 23

We work in the original planar coordinates. The radius `L` is fixed in advance;
`t` is relative radius. The auxiliary flux of the gradient against the reflected
unit radius has a regular derivative even at zero, unlike the polar Laplacian.
This gives an elementary quantitative interior estimate from radial defect.
This is an analytic ingredient towards (23), not a graphical-radius theorem. -/

open Set Filter Topology Real MeasureTheory

noncomputable section
namespace LeanGeometry.Ilmanen1995.PrescribedMode

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "e₁" => ((1, 0) : P)
local notation "e₂" => ((0, 1) : P)

/-- Unit Euclidean direction (the product norm itself is the maximum norm). -/
@[expose] public def dir (s : ℝ) : P := (cos s, sin s)

/-- Circle of physical radius `L * t`. -/
@[expose] public def point (z : P) (L t s : ℝ) : P := z + (L * t) • dir s

/-- Planar Laplacian in the original coordinates. -/
@[expose] public def traceH (u : P → ℝ) (x : P) : ℝ :=
  D (D u) x e₁ e₁ + D (D u) x e₂ e₂

/-- Numerator of the normal component of the graph radius vector, up to sign. -/
@[expose] public def defect (u : P → ℝ) (z x : P) : ℝ :=
  D u x (x - z) - (u x - u z)

private def reflect (s : ℝ) : P := (cos s, -sin s)
private def tangent (s : ℝ) : P := (-sin s, cos s)
private def swapDir (s : ℝ) : P := (sin s, cos s)

private def flux (u : P → ℝ) (z : P) (L t : ℝ) : ℝ :=
  ∫ s in 0..2 * π, L * D u (point z L t s) (reflect s)

private def moment (u : P → ℝ) (z : P) (L t : ℝ) : ℝ :=
  ∫ s in 0..2 * π, (u (point z L t s) - u z) * cos (2 * s)

private def speed (u : P → ℝ) (z : P) (L t : ℝ) : ℝ :=
  ∫ s in 0..2 * π, L * D u (point z L t s) (dir s) * cos (2 * s)

private def rate (u : P → ℝ) (z : P) (L t : ℝ) : ℝ :=
  ∫ s in 0..2 * π, L ^ 2 * D (D u) (point z L t s) (dir s) (reflect s)

variable {u : P → ℝ} {z : P} {L t : ℝ}

private theorem polar_deriv (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (ht : t ∈ Ioo (-2 : ℝ) 2)
    (hf : ContDiffOn ℝ 1 f.uncurry (Ioo (-2 : ℝ) 2 ×ˢ uIcc 0 (2 * π)))
    (hg : Continuous g) (hd : ∀ s, HasDerivAt (fun r ↦ f r s) (g s) t) :
    HasDerivAt (fun r ↦ ∫ s in 0..2 * π, f r s) (∫ s in 0..2 * π, g s) t := by
  have H := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (isOpen_Ioo.mem_nhds ht) hf
  let A := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)
  have he : (fun s ↦ D (fun r ↦ f r s) t) = fun s ↦ A (g s) := by
    funext s
    exact (hd s).hasFDerivAt.fderiv
  rw [he, A.intervalIntegral_comp_comm (hg.intervalIntegrable _ _)] at H
  exact H.hasDerivAt.congr_deriv (by change (1 : ℝ) • (∫ s in 0..2 * π, g s) = _; rw [one_smul])

private theorem point_radial (z : P) (L t s : ℝ) :
    HasDerivAt (fun r ↦ point z L r s) (L • dir s) t := by
  simpa only [point, mul_one] using
    (((hasDerivAt_id' t).const_mul L).smul_const (dir s)).const_add z

private theorem point_angular (z : P) (L t s : ℝ) :
    HasDerivAt (point z L t) ((L * t) • tangent s) s := by
  have hd : HasDerivAt dir (tangent s) s := HasDerivAt.prodMk (hasDerivAt_cos s) (hasDerivAt_sin s)
  exact HasDerivAt.const_add z (HasDerivAt.const_smul (L * t) hd)

private theorem point_smooth (z : P) (L : ℝ) (x : P) :
    ContDiffAt ℝ 1 (Function.uncurry (point z L)) x := by
  change ContDiffAt ℝ 1 (fun p : P ↦ z + (L * p.1) • (cos p.2, sin p.2)) x
  fun_prop

variable (hu : ∀ r ∈ Ioo (-2 : ℝ) 2, ∀ s, ContDiffAt ℝ 2 u (point z L r s))

include hu in
private theorem circle_cont (ht : t ∈ Ioo (-2 : ℝ) 2) :
    Continuous (fun s ↦ u (point z L t s)) ∧
    Continuous (fun s ↦ D u (point z L t s)) ∧
    Continuous (fun s ↦ D (D u) (point z L t s)) := by
  have h (s : ℝ) := (point_angular z L t s).continuousAt
  have h' (s : ℝ) := (hu t ht s).fderiv_right (m := 1) (by norm_num)
  exact ⟨continuous_iff_continuousAt.mpr fun s ↦ (hu t ht s).continuousAt.comp (h s),
    continuous_iff_continuousAt.mpr fun s ↦ (h' s).continuousAt.comp (h s),
    continuous_iff_continuousAt.mpr fun s ↦
      ((h' s).fderiv_right (m := 0) (by norm_num)).continuousAt.comp (h s)⟩

private theorem dir_cont : Continuous dir := continuous_cos.prodMk continuous_sin
private theorem reflect_cont : Continuous reflect := continuous_cos.prodMk continuous_sin.neg
private theorem weight_cont : Continuous (fun s : ℝ ↦ cos (2 * s)) := by fun_prop

include hu in
private theorem flux_deriv (ht : t ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt (flux u z L) (rate u z L t) t := by
  refine polar_deriv (fun r s ↦ L * D u (point z L r s) (reflect s))
    (fun s ↦ L ^ 2 * D (D u) (point z L t s) (dir s) (reflect s)) ht ?_ ?_ ?_
  · intro x hx
    have hd := (hu x.1 hx.1 x.2).fderiv_right (m := 1) (by norm_num)
    have hr : ContDiffAt ℝ 1 (fun p : P ↦ reflect p.2) x := by unfold reflect; fun_prop
    exact (contDiffAt_const.mul ((hd.comp x (point_smooth z L x)).clm_apply hr)).contDiffWithinAt
  · exact continuous_const.mul (((circle_cont hu ht).2.2.clm_apply dir_cont).clm_apply reflect_cont)
  · intro s
    have hd := ((hu t ht s).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have ha := point_radial z L t s
    have hd' := HasFDerivAt.comp_hasDerivAt (f := fun r ↦ point z L r s) t hd.hasFDerivAt ha
    have h := HasDerivAt.clm_apply hd'
      (hasDerivAt_const t (reflect s))
    refine (h.const_mul L).congr_deriv ?_
    simp only [Function.comp_apply, map_zero, add_zero, map_smul, smul_apply, smul_eq_mul]
    ring

include hu in
private theorem moment_deriv (ht : t ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt (moment u z L) (speed u z L t) t := by
  refine polar_deriv (fun r s ↦ (u (point z L r s) - u z) * cos (2*s))
    (fun s ↦ L * D u (point z L t s) (dir s) * cos (2*s)) ht ?_ ?_ ?_
  · intro x hx
    have hd : ContDiffAt ℝ 1 u (point z L x.1 x.2) := (hu x.1 hx.1 x.2).of_le (by norm_num)
    have hr : ContDiffAt ℝ 1 (fun p : P ↦ cos (2 * p.2)) x := by fun_prop
    exact (((hd.comp x (point_smooth z L x)).sub contDiffAt_const).mul hr).contDiffWithinAt
  · exact (continuous_const.mul ((circle_cont hu ht).2.1.clm_apply dir_cont)).mul weight_cont
  · intro s
    have hd := (hu t ht s).differentiableAt (by norm_num)
    refine (((hd.hasFDerivAt.comp_hasDerivAt t (point_radial z L t s)).sub_const
      (u z)).mul_const (cos (2*s))).congr_deriv ?_
    rw [map_smul, smul_eq_mul]

private theorem expand (A : P →L[ℝ] ℝ) (x : P) : A x = x.1 * A e₁ + x.2 * A e₂ := by
  have hx : x.1 • e₁ + x.2 • e₂ = x := by ext <;> simp
  conv => lhs; rw [← hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private theorem bilinear (H : P →L[ℝ] P →L[ℝ] ℝ) (x y : P) :
    H x y = x.1 * (y.1 * H e₁ e₁ + y.2 * H e₁ e₂) +
      x.2 * (y.1 * H e₂ e₁ + y.2 * H e₂ e₂) := by
  rw [← expand, ← expand]
  have hx : x.1 • e₁ + x.2 • e₂ = x := by ext <;> simp
  conv => lhs; rw [← hx, map_add, map_smul, map_smul, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

private theorem reflect_hess {x : P} (hx : ContDiffAt ℝ 2 u x) (s : ℝ) :
    D (D u) x (dir s) (reflect s) = D (D u) x e₁ e₁ * cos s ^ 2 -
      D (D u) x e₂ e₂ * sin s ^ 2 := by
  rw [bilinear, hx.isSymmSndFDerivAt (by simp) e₂ e₁]
  simp only [dir, reflect]
  ring

include hu in
private theorem rate_zero : rate u z L 0 =
    π * L ^ 2 * (D (D u) z e₁ e₁ - D (D u) z e₂ e₂) := by
  have hz : ContDiffAt ℝ 2 u z := by simpa [point] using hu 0 (by constructor <;> norm_num) 0
  unfold rate
  simp only [point, mul_zero, zero_smul, add_zero, reflect_hess hz]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sq, integral_sin_sq, sin_two_pi, sin_zero]
  ring

private theorem angular_parts {A f g h : ℝ → ℝ} {a b c : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hA : A (2 * π) = A 0)
    (hd : ∀ s, HasDerivAt A (a * f s + b * g s - c * h s) s) :
    a * (∫ s in 0..2 * π, f s) + b * (∫ s in 0..2 * π, g s) = c * (∫ s in 0..2 * π, h s) := by
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun s ↦ a * f s + b * g s - c * h s) (a := 0) (b := 2 * π)
    (fun s _ ↦ hd s) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [hA, sub_self, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at H
  exact sub_eq_zero.mp H

private theorem angular_grad (A : P →L[ℝ] ℝ) (s : ℝ) :
    A (tangent s) * sin (2*s) = A (dir s) * cos (2*s) - A (reflect s) := by
  rw [expand A (tangent s), expand A (dir s), expand A (reflect s), sin_two_mul, cos_two_mul']
  simp only [tangent, dir, reflect]
  linear_combination (cos s * A e₁ - sin s * A e₂) * (sin_sq_add_cos_sq s).symm

private theorem angular_hess {x : P} (hx : ContDiffAt ℝ 2 u x) (s : ℝ) :
    D (D u) x (tangent s) (swapDir s) = traceH u x * cos (2*s) -
      D (D u) x (dir s) (reflect s) := by
  rw [reflect_hess hx, bilinear, hx.isSymmSndFDerivAt (by simp) e₂ e₁, cos_two_mul']
  simp only [tangent, swapDir, traceH]
  ring

include hu in
private theorem flux_moment (ht : t ∈ Ioo (-2 : ℝ) 2) :
    t * speed u z L t + 2 * moment u z L t = t * flux u z L t := by
  obtain ⟨hc, hd, _⟩ := circle_cont hu ht
  refine angular_parts (A := fun s ↦ (u (point z L t s) - u z) * sin (2*s))
    (f := fun s ↦ L * D u (point z L t s) (dir s) * cos (2*s))
    (g := fun s ↦ (u (point z L t s) - u z) * cos (2*s))
    (h := fun s ↦ L * D u (point z L t s) (reflect s))
    (a := t) (b := 2) (c := t) ((continuous_const.mul (hd.clm_apply dir_cont)).mul weight_cont)
    ((hc.sub continuous_const).mul weight_cont) (continuous_const.mul (hd.clm_apply reflect_cont))
    (by simp [sin_two_mul]) ?_
  intro s
  have h := (hu t ht s).differentiableAt (by norm_num)
  have h₁ := h.hasFDerivAt.comp_hasDerivAt (f := point z L t) s (point_angular z L t s)
  have h₂ := ((hasDerivAt_id' s).const_mul 2).sin
  refine ((h₁.sub_const (u z)).mul h₂).congr_deriv ?_
  simp only [map_smul, smul_eq_mul, Function.comp_apply]
  linear_combination L * t * angular_grad (D u (point z L t s)) s

private def forcing (u : P → ℝ) (z : P) (L t : ℝ) : ℝ :=
  ∫ s in 0..2 * π, L ^ 2 * (traceH u (point z L t s) - traceH u z) * cos (2*s)

include hu in
private theorem flux_rate (ht : t ∈ Ioo (-2 : ℝ) 2) :
    t * rate u z L t - flux u z L t = t * forcing u z L t := by
  obtain ⟨_, hd, hH⟩ := circle_cont hu ht
  have hc : Continuous (fun s ↦ traceH u (point z L t s)) :=
    ((hH.clm_apply continuous_const).clm_apply continuous_const).add
      ((hH.clm_apply continuous_const).clm_apply continuous_const)
  have h := angular_parts (A := fun s ↦ L * D u (point z L t s) (swapDir s) -
      t * L ^ 2 * traceH u z / 2 * sin (2*s))
    (f := fun s ↦ L ^ 2 * (traceH u (point z L t s) - traceH u z) * cos (2*s))
    (g := fun s ↦ L * D u (point z L t s) (reflect s))
    (h := fun s ↦ L ^ 2 * D (D u) (point z L t s) (dir s) (reflect s))
    (a := t) (b := 1) (c := t)
    ((continuous_const.mul (hc.sub continuous_const)).mul weight_cont)
    (continuous_const.mul (hd.clm_apply reflect_cont))
    (continuous_const.mul ((hH.clm_apply dir_cont).clm_apply reflect_cont))
    (by simp [point, dir, swapDir, sin_two_mul])
  suffices t * forcing u z L t + 1 * flux u z L t = t * rate u z L t by linarith
  apply h
  intro s
  have hD := ((hu t ht s).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₁ := hD.hasFDerivAt.comp_hasDerivAt (f := point z L t) s (point_angular z L t s)
  have h₂ : HasDerivAt swapDir (reflect s) s := HasDerivAt.prodMk (hasDerivAt_sin s) (hasDerivAt_cos s)
  have h₃ := ((hasDerivAt_id' s).const_mul 2).sin
  refine (((HasDerivAt.clm_apply h₁ h₂).const_mul L).sub
    (h₃.const_mul (t * L ^ 2 * traceH u z / 2))).congr_deriv ?_
  simp only [map_smul, smul_apply, smul_eq_mul, Function.comp_apply, angular_hess (hu t ht s)]
  ring

private theorem mono_unit {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d, HasDerivAt f d t ∧ 0 ≤ d) :
    MonotoneOn f (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hc
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨_, h, _⟩ := hd x hx
    exact h.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨_, h, h'⟩ := hd x hx
    rwa [h.deriv]

private theorem compare {F m v : ℝ → ℝ} {A B : ℝ} (hB : 0 ≤ B) (hA : 3 * B / 2 ≤ A)
    (hF : ContinuousOn F (Icc 0 1)) (hF₀ : F 0 = A)
    (hF' : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ d, HasDerivAt F d r ∧ |d| ≤ B / 16)
    (hm : ContinuousOn m (Icc 0 1)) (hm' : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt m (v r) r)
    (hid : ∀ r ∈ Ioc (0 : ℝ) 1, r * v r + 2 * m r = r ^ 2 * F r)
    (ht : t ∈ Ioc (0 : ℝ) 1) : B / 4 * t ^ 2 ≤ t * v t - m t := by
  have hup : MonotoneOn (fun r ↦ B / 16 * r - F r) (Icc (0 : ℝ) 1) := by
    apply mono_unit ((continuousOn_const.mul continuousOn_id).sub hF)
    intro r hr
    obtain ⟨d, hd, hd'⟩ := hF' r hr
    refine ⟨_, ((hasDerivAt_id' r).const_mul (B / 16)).sub hd, ?_⟩
    linarith [(abs_le.mp hd').2]
  have hlo : MonotoneOn (fun r ↦ F r + B / 16 * r) (Icc (0 : ℝ) 1) := by
    apply mono_unit (hF.add (continuousOn_const.mul continuousOn_id))
    intro r hr
    obtain ⟨d, hd, hd'⟩ := hF' r hr
    refine ⟨_, hd.add ((hasDerivAt_id' r).const_mul (B / 16)), ?_⟩
    linarith [(abs_le.mp hd').1]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hb (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : A - B / 16 ≤ F r ∧ F r ≤ A + B / 16 := by
    have h := hup h0 hr hr.1
    have k := hlo h0 hr hr.1
    dsimp only at h k
    rw [hF₀] at h k
    constructor <;> linarith [mul_le_mul_of_nonneg_left hr.2 hB]
  let c := (A + B / 16) / 4
  have hbar : MonotoneOn (fun r ↦ c * r ^ 4 - r ^ 2 * m r) (Icc (0 : ℝ) 1) := by
    apply mono_unit ((continuousOn_const.mul (continuousOn_id.pow 4)).sub
      ((continuousOn_id.pow 2).mul hm))
    intro r hr
    have h : r * v r + 2 * m r ≤ r ^ 2 * (A + B / 16) := by
      rw [hid r ⟨hr.1, hr.2.le⟩]
      exact mul_le_mul_of_nonneg_left (hb r ⟨hr.1.le, hr.2.le⟩).2 (sq_nonneg r)
    refine ⟨r * (r ^ 2 * (A + B / 16) - (r * v r + 2 * m r)), ?_,
      mul_nonneg hr.1.le (sub_nonneg.mpr h)⟩
    refine (((hasDerivAt_pow 4 r).const_mul c).sub
      ((hasDerivAt_pow 2 r).mul (hm' r hr))).congr_deriv ?_
    dsimp only [c]
    ring
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have h := hbar h0 ht' ht.1.le
  dsimp only at h
  have hmup : m t ≤ c * t ^ 2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht.1)
    linarith
  dsimp only [c] at hmup
  linarith [mul_le_mul_of_nonneg_left (hb t ht').1 (sq_nonneg t), hid t ht,
    mul_le_mul_of_nonneg_left hA (sq_nonneg t), mul_nonneg (sq_nonneg t) hB]

private theorem in_range {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : r ∈ Ioo (-2 : ℝ) 2 :=
  ⟨by linarith [hr.1], by linarith [hr.2]⟩

private theorem flux_zero (hz : D u z = 0) (L : ℝ) : flux u z L 0 = 0 := by
  simp [flux, point, hz]

private def quotient (u : P → ℝ) (z : P) (L : ℝ) :=
  Function.update (fun r ↦ flux u z L r / r) 0 (rate u z L 0)

include hu in
private theorem quotient_deriv (ht : t ∈ Ioc (0 : ℝ) 1) :
    HasDerivAt (quotient u z L) (forcing u z L t / t) t := by
  have hr := in_range ⟨ht.1.le, ht.2⟩
  have h := (flux_deriv hu hr).div (hasDerivAt_id' t) ht.1.ne'
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [mul_one, mul_comm (rate u z L t), flux_rate hu hr]
    field_simp [ht.1.ne']
  · filter_upwards [eventually_ne_nhds ht.1.ne'] with r hr'
    exact Function.update_of_ne hr' _ _

include hu in
private theorem quotient_cont (hz : D u z = 0) : ContinuousOn (quotient u z L) (Icc 0 1) := by
  intro r hr
  apply ContinuousAt.continuousWithinAt
  rcases hr.1.eq_or_lt with h | h
  · subst r
    apply continuousAt_update_same.mpr
    simpa only [zero_add, flux_zero hz, sub_zero, smul_eq_mul, div_eq_inv_mul] using
      (flux_deriv hu (in_range hr)).tendsto_slope_zero
  · exact (quotient_deriv hu ⟨h, hr.2⟩).continuousAt

variable {b : ℝ}

private theorem forcing_bound (ht : t ∈ Ioo (0 : ℝ) 1)
    (hΔ : ∀ s, |L ^ 2 * (traceH u (point z L t s) - traceH u z)| ≤ b * t / 32) :
    |forcing u z L t / t| ≤ π * b / 16 := by
  rw [abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1, ← Real.norm_eq_abs]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s ↦ L ^ 2 * (traceH u (point z L t s) - traceH u z) * cos (2*s))
    (C := b * t / 32) ?_)
  · rw [sub_zero, abs_of_pos (by positivity : 0 < 2 * π)]
    exact le_of_eq (by ring)
  · intro s _
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hΔ s)

include hu in
private theorem moment_lower (hz : D u z = 0) (hb : 0 ≤ b)
    (hgap : 3 * b / 2 ≤ L ^ 2 * (D (D u) z e₁ e₁ - D (D u) z e₂ e₂))
    (hΔ : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ s,
      |L ^ 2 * (traceH u (point z L r s) - traceH u z)| ≤ b * r / 32)
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    π * b / 4 * t ^ 2 ≤ t * speed u z L t - moment u z L t := by
  refine compare (A := rate u z L 0) (mul_nonneg pi_pos.le hb) ?_ (quotient_cont hu hz)
    (Function.update_self ..) ?_ ?_ ?_ ?_ ht
  · rw [rate_zero hu]
    linarith [mul_le_mul_of_nonneg_left hgap pi_pos.le]
  · intro r hr
    exact ⟨_, quotient_deriv hu ⟨hr.1, hr.2.le⟩, forcing_bound hr (hΔ r hr)⟩
  · exact fun _ hr ↦ (moment_deriv hu (in_range hr)).continuousAt.continuousWithinAt
  · exact fun _ hr ↦ moment_deriv hu (in_range ⟨hr.1.le, hr.2.le⟩)
  · intro r hr
    rw [flux_moment hu (in_range ⟨hr.1.le, hr.2⟩), quotient, Function.update_of_ne hr.1.ne']
    field_simp [hr.1.ne']

include hu in
private theorem defect_mode (ht : t ∈ Ioo (-2 : ℝ) 2) :
    (∫ s in 0..2 * π, defect u z (point z L t s) * cos (2*s)) =
      t * speed u z L t - moment u z L t := by
  obtain ⟨hc, hd, _⟩ := circle_cont hu ht
  unfold speed moment
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (f := fun s ↦ t * (L * D u (point z L t s) (dir s) * cos (2*s)))
    (g := fun s ↦ (u (point z L t s) - u z) * cos (2*s))
    ((continuous_const.mul ((continuous_const.mul (hd.clm_apply dir_cont)).mul weight_cont)).intervalIntegrable _ _)
    (((hc.sub continuous_const).mul weight_cont).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [defect, point, add_sub_cancel_left, map_smul, smul_eq_mul]
  ring

private theorem square_bound {g : ℝ → ℝ} (hg : Continuous g) (hb : 0 ≤ b)
    (hm : π * b / 4 * t ^ 2 ≤ ∫ s in 0..2 * π, g s * cos (2*s)) :
    π * b ^ 2 / 32 * t ^ 4 ≤ ∫ s in 0..2 * π, g s ^ 2 := by
  let c := b * t ^ 2 / 8
  have h : (∫ s in 0..2 * π, 2 * c * (g s * cos (2*s)) - c ^ 2) ≤
      ∫ s in 0..2 * π, g s ^ 2 := by
    apply intervalIntegral.integral_mono_on (by positivity)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro s _
    have hc : cos (2*s) ^ 2 ≤ 1 := by linarith [sin_sq_add_cos_sq (2*s), sq_nonneg (sin (2*s))]
    have hh := mul_le_mul_of_nonneg_left hc (sq_nonneg c)
    nlinarith [sq_nonneg (g s - c * cos (2*s))]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul] at h
  have h' := mul_le_mul_of_nonneg_left hm (by unfold c; positivity : 0 ≤ 2 * c)
  dsimp only [c] at h h'
  linarith

/-- The angular energy on *every* circle at relative radius in `(0,1]` detects
an anisotropic central Hessian, provided the scaled trace has small linear oscillation.
No modulus of continuity of the full Hessian is assumed. -/
public theorem angular_energy_lower
    (hs : ∀ r ∈ Ioo (-2 : ℝ) 2, ∀ s, ContDiffAt ℝ 2 u (point z L r s))
    (hz : D u z = 0) (hb : 0 ≤ b)
    (hgap : 3 * b / 2 ≤ L ^ 2 * (D (D u) z e₁ e₁ - D (D u) z e₂ e₂))
    (hΔ : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ s,
      |L ^ 2 * (traceH u (point z L r s) - traceH u z)| ≤ b * r / 32)
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    π * b ^ 2 / 32 * t ^ 4 ≤ ∫ s in 0..2 * π, defect u z (point z L t s) ^ 2 := by
  have hr := in_range ⟨ht.1.le, ht.2⟩
  obtain ⟨hc, hd, _⟩ := circle_cont hs hr
  have hp : Continuous (point z L t) := continuous_iff_continuousAt.mpr fun s ↦
    (point_angular z L t s).continuousAt
  apply square_bound (g := fun s ↦ defect u z (point z L t s)) _ hb
  · rw [defect_mode hs hr]
    exact moment_lower hs hz hb hgap hΔ ht
  · exact (hd.clm_apply (hp.sub continuous_const)).sub (hc.sub continuous_const)

/-- Polar form of the scale-invariant radial defect energy on the planar annulus
`L/2 ≤ |x-z| ≤ L`. It has no singular endpoint. -/
@[expose] public def annulusEnergy (u : P → ℝ) (z : P) (L : ℝ) : ℝ :=
  ∫ r in (1/2 : ℝ)..1, (∫ s in 0..2 * π, defect u z (point z L r s) ^ 2) / (L ^ 2 * r ^ 3)

include hu in
private theorem energy_cont (ht : t ∈ Ioo (-2 : ℝ) 2) :
    ContinuousAt (fun r ↦ ∫ s in 0..2 * π, defect u z (point z L r s) ^ 2) t := by
  let f := fun r s ↦ defect u z (point z L r s) ^ 2
  have h : ContDiffOn ℝ 1 f.uncurry (Ioo (-2 : ℝ) 2 ×ˢ uIcc 0 (2 * π)) := by
    intro x hx
    have hp := point_smooth z L x
    have hd := (hu x.1 hx.1 x.2).fderiv_right (m := 1) (by norm_num)
    have hc : ContDiffAt ℝ 1 u (point z L x.1 x.2) := (hu x.1 hx.1 x.2).of_le (by norm_num)
    exact ((((hd.comp x hp).clm_apply (hp.sub contDiffAt_const)).sub
      ((hc.comp x hp).sub contDiffAt_const)).pow 2).contDiffWithinAt
  exact (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (isOpen_Ioo.mem_nhds ht) h).continuousAt

/-- Annular lower bound in dimensionless units: `b` is now a curvature
multiplied by the physical radius `L`. -/
public theorem annulus_energy_lower
    (hs : ∀ r ∈ Ioo (-2 : ℝ) 2, ∀ s, ContDiffAt ℝ 2 u (point z L r s))
    (hz : D u z = 0) (hL : 0 < L) (hb : 0 ≤ b)
    (hgap : 3 * b / 2 ≤ L * (D (D u) z e₁ e₁ - D (D u) z e₂ e₂))
    (hΔ : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ s,
      |L * (traceH u (point z L r s) - traceH u z)| ≤ b * r / 32) :
    π * b ^ 2 / 128 ≤ annulusEnergy u z L := by
  have hgap' : 3 * (L * b) / 2 ≤ L ^ 2 * (D (D u) z e₁ e₁ - D (D u) z e₂ e₂) := by
    linarith [mul_le_mul_of_nonneg_left hgap hL.le]
  have hΔ' : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ s,
      |L ^ 2 * (traceH u (point z L r s) - traceH u z)| ≤ L * b * r / 32 := by
    intro r hr s
    rw [sq, mul_assoc, abs_mul, abs_of_pos hL]
    linarith [mul_le_mul_of_nonneg_left (hΔ r hr s) hL.le]
  have hi : (1/2 : ℝ) ≤ 1 := by norm_num
  have hr (r : ℝ) (h : r ∈ Icc (1/2 : ℝ) 1) : r ∈ Ioc (0 : ℝ) 1 :=
    ⟨by linarith [h.1], h.2⟩
  calc
    π * b ^ 2 / 128 = ∫ _r in (1/2 : ℝ)..1, π * b ^ 2 / 64 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ annulusEnergy u z L := by
      unfold annulusEnergy
      apply intervalIntegral.integral_mono_on hi intervalIntegrable_const
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hi]
        intro r h
        have h' := hr r h
        have hpos := h'.1
        exact ((energy_cont hs (in_range ⟨hpos.le, h'.2⟩)).div
          (continuousAt_const.mul (continuousAt_id.pow 3)) (by dsimp; positivity)).continuousWithinAt
      · intro r h
        have h' := hr r h
        have hpos := h'.1
        rw [le_div_iff₀ (by positivity)]
        apply le_trans _ (angular_energy_lower hs hz (mul_nonneg hL.le hb) hgap' hΔ' h')
        linarith [mul_le_mul_of_nonneg_left h.1 (by positivity : 0 ≤ π * L ^ 2 * b ^ 2 * r ^ 3)]

end LeanGeometry.Ilmanen1995.PrescribedMode
