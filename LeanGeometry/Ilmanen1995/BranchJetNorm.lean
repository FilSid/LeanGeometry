module

public import LeanGeometry.Ilmanen1995.BranchJetDerivative
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The radial norm of a conformal Taylor term

The leading differential remains weakly conformal by scaling. Euler's
identity then makes the angular derivative of the norm square zero.
This argument does not assume an analytic normal form.
-/

namespace LeanGeometry.Ilmanen1995

open Asymptotics Filter Function Set Topology
open scoped ContDiff InnerProductSpace

private theorem leading_limit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℂ → F} {n : ℕ} (h : HasFirstTerm G n) (hs : ContDiffAt ℝ ∞ G 0)
    {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (fun t : ℝ ↦ (t ^ n)⁻¹ • G (t • z)) (𝓝[>] 0) (𝓝 (originTerm G n z)) := by
  have h0 : Tendsto (fun t : ℝ ↦ t • z) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_smul] using ht.smul (tendsto_const_nhds (x := z))
  have ho := (h.taylor_remainder hs).trans_isLittleO
    (isLittleO_norm_pow_norm_pow n.lt_succ_self)
  have he := ho.tendsto_inv_smul_nhds_zero.comp h0
  rw [← tendsto_sub_nhds_zero_iff]
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  simp only [comp_apply, norm_smul, Real.norm_of_nonneg hp.le, hz, mul_one, originTerm_smul,
    smul_sub, inv_smul_smul₀ (pow_ne_zero n hp.ne')]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℂ → E}

/-- A weakly conformal linear map multiplies all lengths by its norm and
sends perpendicular vectors to perpendicular vectors. -/
public theorem clm_norm_orthogonal {L : ℂ →L[ℝ] E}
    (hn : ‖L 1‖ = ‖L Complex.I‖) (ho : ⟪L 1, L Complex.I⟫_ℝ = 0) (v : ℂ) :
    ‖L v‖ = ‖L‖ * ‖v‖ ∧ ⟪L v, L (v * Complex.I)⟫_ℝ = 0 := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  have hv' : v * Complex.I = -v.im • (1 : ℂ) + v.re • Complex.I := by
    apply Complex.ext <;> simp
  have hLv : L v = v.re • L 1 + v.im • L Complex.I := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
  constructor
  · rw [norm_clm_eq_norm_one_of_conformal hn ho]
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hLv, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      ho, mul_zero, mul_zero, mul_zero, add_zero, ← hn, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  · rw [hLv, hv', map_add, map_smul, map_smul]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ← hn, ho, show ⟪L Complex.I,L 1⟫_ℝ = 0 from (real_inner_comm _ _).trans ho]
    ring

/-- The leading derivative satisfies the conformal identities at every
unit direction. -/
public theorem HasFirstTerm.conformal_derivative {n : ℕ} (h : HasFirstTerm G (n + 1))
    (hs : ContDiffAt ℝ ∞ G 0)
    (hc : ∀ᶠ w in 𝓝 (0 : ℂ), ‖fderiv ℝ G w 1‖ = ‖fderiv ℝ G w Complex.I‖ ∧
      ⟪fderiv ℝ G w 1, fderiv ℝ G w Complex.I⟫_ℝ = 0)
    {z : ℂ} (hz : ‖z‖ = 1) :
    let L := originTerm (fderiv ℝ G) n z
    ‖L z‖ = ‖L‖ ∧ ⟪L z, L (z * Complex.I)⟫_ℝ = 0 := by
  intro L
  let A (t : ℝ) := (t ^ n)⁻¹ • fderiv ℝ G (t • z)
  have hA : Tendsto A (𝓝[>] 0) (𝓝 L) :=
    leading_limit (h.derivative hs) (hs.fderiv_right (by simp)) hz
  have h0 : Tendsto (fun t : ℝ ↦ t • z) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_smul] using ht.smul (tendsto_const_nhds (x := z))
  have ht (v : ℂ) : Tendsto (fun t ↦ A t v) (𝓝[>] 0) (𝓝 (L v)) :=
    ((ContinuousLinearMap.apply ℝ E v).continuous.tendsto L).comp hA
  have he : ‖L 1‖ = ‖L Complex.I‖ := by
    refine tendsto_nhds_unique_of_eventuallyEq (ht 1).norm (ht Complex.I).norm ?_
    filter_upwards [h0.eventually hc] with t h'
    simp only [A,smul_apply,norm_smul,h'.1]
  have ho : ⟪L 1,L Complex.I⟫_ℝ = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq ((ht 1).inner (𝕜 := ℝ) (ht Complex.I)) tendsto_const_nhds ?_
    filter_upwards [h0.eventually hc] with t h'
    simp only [A,smul_apply,real_inner_smul_left,real_inner_smul_right,h'.2,mul_zero]
  simpa only [hz,mul_one] using clm_norm_orthogonal he ho z

private theorem extend_unit_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} {n : ℕ} {c : ℝ}
    (he : ∀ z : ℂ, ‖z‖ = 1 → ‖originTerm f n z‖ = c) (w : ℂ) :
    ‖originTerm f n w‖ = c * ‖w‖ ^ n := by
  let v := circleMap 0 1 w.arg
  have hv : ‖v‖ = 1 := by simp [v, circleMap]
  have hw : ‖w‖ • v = w := by
    rw [← circleMap_zero_norm_arg w] -- retain the original argument on the left
    simp [v, circleMap, Complex.real_smul]
  calc
    _ = ‖originTerm f n (‖w‖ • v)‖ := by rw [hw]
    _ = _ := by
      rw [originTerm_smul, norm_smul, Real.norm_of_nonneg (by positivity), he _ hv, mul_comm]

/-- Both radial sizes have exact power laws, with the same leading
coefficient and the derivative factor n+1. -/
public theorem HasFirstTerm.exists_radial_norm {n : ℕ} (h : HasFirstTerm G (n + 1))
    (hs : ContDiffAt ℝ ∞ G 0)
    (hc : ∀ᶠ w in 𝓝 (0 : ℂ), ‖fderiv ℝ G w 1‖ = ‖fderiv ℝ G w Complex.I‖ ∧
      ⟪fderiv ℝ G w 1, fderiv ℝ G w Complex.I⟫_ℝ = 0) :
    ∃ c > (0 : ℝ),
      (∀ w, ‖originTerm G (n + 1) w‖ = c * ‖w‖ ^ (n + 1)) ∧
      (∀ w, ‖originTerm (fderiv ℝ G) n w‖ = ((n : ℝ) + 1) * c * ‖w‖ ^ n) := by
  let P := originTerm G (n + 1)
  let D := originTerm (fderiv ℝ G) n
  let γ := circleMap 0 1
  have hγ (t : ℝ) : ‖γ t‖ = 1 := by simp [γ,circleMap]
  have hd (t : ℝ) : HasDerivAt (fun r ↦ ‖P (γ r)‖ ^ 2) 0 t := by
    have hh := (h.conformal_derivative hs hc (hγ t)).2
    rw [originTerm_fderiv_self, real_inner_smul_left] at hh
    have hv : ⟪P (γ t), D (γ t) (γ t * Complex.I)⟫_ℝ = 0 :=
      (mul_eq_zero.mp hh).resolve_left (by positivity)
    have hp := (hasFDerivAt_originTerm hs n (γ t)).comp_hasDerivAt t
      (hasDerivAt_circleMap 0 1 t)
    change HasDerivAt (P ∘ γ) (D (γ t) (γ t * Complex.I)) t at hp
    simpa only [Function.comp_apply, hv, mul_zero] using hp.norm_sq
  let c := ‖P (γ 0)‖
  have hu (z : ℂ) (hz : ‖z‖ = 1) : ‖P z‖ = c := by
    have hh := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) z.arg 0
    have he : γ z.arg = z := by unfold γ; rw [← hz, circleMap_zero_norm_arg]
    rw [he] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh
  have hp := extend_unit_norm (f := G) (n := n + 1) hu
  have hc' : 0 < c := by
    obtain ⟨z,hz⟩ := h.2
    have hpos := norm_pos_iff.mpr hz
    rw [hp] at hpos
    exact pos_of_mul_pos_left hpos (by positivity)
  refine ⟨c,hc',hp,extend_unit_norm ?_⟩
  intro z hz
  have he := (h.conformal_derivative hs hc hz).1
  rw [originTerm_fderiv_self, norm_smul, Real.norm_of_nonneg (by positivity), hu _ hz] at he
  exact he.symm

end LeanGeometry.Ilmanen1995
