module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Half-Hölder continuity of the derivative from a uniform remainder -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff Topology

namespace SurfaceHeight

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set X} {F : X → E} {x : X} {K : ℝ}

private theorem hasDerivative (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    {D : X →L[ℝ] E}
    (h : ∀ y ∈ Ω, ‖F y - F x - D (y-x)‖ ≤ K * Real.sqrt ‖y-x‖ * ‖y-x‖) :
    HasFDerivAt F D x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have ht : Tendsto (fun v : X ↦ K * Real.sqrt ‖v‖) (𝓝 0) (𝓝 0) := by
    simpa using (((tendsto_id : Tendsto id (𝓝 (0:X)) (𝓝 0)).norm.sqrt).const_mul K)
  have ht' : Tendsto (fun v ↦ x+v) (𝓝 (0:X)) (𝓝 x) := by
    exact (continuous_const.add continuous_id).tendsto' (0:X) x (add_zero x)
  filter_upwards [ht'.eventually (hΩ.mem_nhds hx),ht.eventually_lt_const hε] with v hv hv'
  have hh := h _ hv
  rw [add_sub_cancel_left] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hv'.le (norm_nonneg _))

private theorem derivative_bound
    (hk : 0 ≤ K)
    (ht : ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖F y - F x - fderiv ℝ F x (y-x)‖ ≤ K * Real.sqrt ‖y-x‖ * ‖y-x‖)
    {a b : X} (ha : a ∈ Ω) (hb : b ∈ Ω)
    (hu : ∀ v : X, ‖v‖ = 1 → b + ‖b-a‖ • v ∈ Ω) :
    ‖fderiv ℝ F b - fderiv ℝ F a‖ ≤ 6*K * Real.sqrt ‖b-a‖ := by
  by_cases he : b = a
  · simp [he]
  let d := ‖b-a‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let z := b + d • v
  have hz : z ∈ Ω := hu v hv
  have hz1 : ‖z-b‖ = d := by
    rw [show z = _ from rfl,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le,hv,mul_one]
  have hz2 : ‖z-a‖ ≤ 2*d := by
    have hh := norm_sub_le_norm_sub_add_norm_sub z b a
    rw [hz1] at hh
    exact hh.trans (by change d+d ≤ 2*d; linarith)
  have hs : Real.sqrt ‖z-a‖ ≤ 2*Real.sqrt d := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hd.le]
    linarith
  let R (x y : X) := F y - F x - fderiv ℝ F x (y-x)
  have hI : d • ((fderiv ℝ F b - fderiv ℝ F a) v) = R a z - R a b - R b z := by
    unfold R z
    rw [sub_apply,smul_sub,← map_smul,← map_smul,add_sub_cancel_left,
      add_sub_right_comm,map_add]
    abel
  have h1 : ‖R a z‖ ≤ 4*K*Real.sqrt d*d := by
    apply (ht _ ha _ hz).trans
    calc
      _ ≤ K*(2*Real.sqrt d)*(2*d) := by gcongr
      _ = _ := by ring
  have h2 : ‖R a b‖ ≤ K * Real.sqrt d * d := ht _ ha _ hb
  have h3 : ‖R b z‖ ≤ K * Real.sqrt d * d := by
    simpa only [hz1] using ht _ hb _ hz
  have hh := (norm_sub_le (R a z - R a b) (R b z)).trans
    (add_le_add (norm_sub_le _ _) le_rfl)
  rw [← hI,norm_smul,Real.norm_of_nonneg hd.le] at hh
  apply le_of_mul_le_mul_left _ hd
  change _ ≤ d * (6*K*Real.sqrt d)
  linarith only [hh,h1,h2,h3]

private theorem on_inner_ball
    (hk : 0 ≤ K)
    (ht : ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖F y - F x - fderiv ℝ F x (y-x)‖ ≤ K * Real.sqrt ‖y-x‖ * ‖y-x‖)
    {r : ℝ} (h : Metric.ball x (3*r) ⊆ Ω) {a b : X}
    (ha : a ∈ Metric.ball x r) (hb : b ∈ Metric.ball x r) :
    ‖fderiv ℝ F b - fderiv ℝ F a‖ ≤ 6*K * Real.sqrt ‖b-a‖ := by
  rw [Metric.mem_ball,dist_eq_norm] at ha hb
  have hsub : Metric.ball x r ⊆ Ω :=
    (Metric.ball_subset_ball (by linarith [norm_nonneg (b-x)])).trans h
  apply derivative_bound hk ht (hsub (by rwa [Metric.mem_ball,dist_eq_norm]))
    (hsub (by rwa [Metric.mem_ball,dist_eq_norm]))
  intro v hv
  apply h
  rw [Metric.mem_ball,dist_eq_norm,add_sub_right_comm]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),hv,mul_one]
  linarith [norm_sub_le_norm_sub_add_norm_sub b x a,norm_sub_rev x a]

private theorem contDiffOn_of_remainder (hΩ : IsOpen Ω)
    (hk : 0 ≤ K)
    (ht : ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖F y - F x - fderiv ℝ F x (y-x)‖ ≤ K * Real.sqrt ‖y-x‖ * ‖y-x‖) :
    ContDiffOn ℝ 1 F Ω := by
  rw [← zero_add (1 : WithTop ℕ∞),contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  refine ⟨fun a ha ↦ (hasDerivative hΩ ha (ht a ha)).differentiableAt.differentiableWithinAt,
    by simp,contDiffOn_zero.mpr ?_⟩
  intro a ha
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds ha)
  have h : Metric.ball a (3*(r/3)) ⊆ Ω := by rwa [mul_div_cancel₀ _ (by norm_num : (3:ℝ)≠0)]
  have hp : 0 < r/3 := by positivity
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have hn : Tendsto (fun b ↦ 6*K*Real.sqrt ‖b-a‖) (𝓝 a) (𝓝 0) := by
    simpa using ((((tendsto_id : Tendsto id (𝓝 a) (𝓝 a)).sub_const a).norm.sqrt).const_mul (6*K))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hn
    (Eventually.of_forall fun _ ↦ dist_nonneg)
  filter_upwards [Metric.ball_mem_nhds a hp] with b hb
  rw [dist_eq_norm]
  exact on_inner_ball hk ht h (Metric.mem_ball_self hp) hb

end SurfaceHeight

end LeanGeometry.Ilmanen1995
