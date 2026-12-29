module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Laplace asymptotics under an asymptotically negligible change of potential

A relative growth bound at infinity gives affine minorants with slope
arbitrarily close to one. After scaling the integration parameter, these
minorants transfer the leading coefficient of the Laplace integral.
-/

public section
namespace LeanGeometry

open Filter Real Set Topology MeasureTheory

variable {X : Type*} {F G : X → ℝ}

private theorem affine_minorant_of_ratio {c : ℝ} (hG : ∀ x, 0 ≤ G x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ A, ∀ x, A ≤ F x + c → |G x / (F x + c) - 1| ≤ ε)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    ∃ D : ℝ, ∀ x, u * F x - D ≤ G x := by
  obtain ⟨A,hA⟩ := h (1 - u) (sub_pos.mpr hu')
  let M := max A 1
  have hM : 0 < M := one_pos.trans_le (le_max_right _ _)
  refine ⟨u * (M - c), fun x ↦ ?_⟩
  by_cases hx : M ≤ F x + c
  · have h' := (abs_le.mp (hA x ((le_max_left _ _).trans hx))).1
    have hb : u ≤ G x / (F x + c) := by linarith only [h']
    linarith only [(le_div_iff₀ (hM.trans_le hx)).mp hb, mul_pos hu hM]
  have hb := mul_le_mul_of_nonneg_left (le_of_not_ge hx) hu.le
  linarith only [hb, hG x]

variable [MeasurableSpace X] {μ : Measure X}

private theorem laplace_majorant (hG : Measurable G)
    (hF : ∀ v : ℝ, 0 < v → Integrable (fun x ↦ exp (-v * F x)) μ)
    {u D v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : ∀ x, u * F x - D ≤ G x) :
    Integrable (fun x ↦ exp (-v * G x)) μ ∧
      (∫ x, exp (-v * G x) ∂μ) ≤ exp (v * D) * ∫ x, exp (-(u * v) * F x) ∂μ := by
  have hi := (hF (u * v) (mul_pos hu hv)).const_mul (exp (v * D))
  have hb (x : X) : exp (-v * G x) ≤ exp (v * D) * exp (-(u * v) * F x) := by
    rw [← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (h x) hv.le]
  have hg : Integrable (fun x ↦ exp (-v * G x)) μ := by
    refine hi.mono' ((hG.const_mul (-v)).exp.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact hb x
  refine ⟨hg, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hg hi hb

private theorem exists_close_scale {L b : ℝ} {d : ℕ} (hb : L < b) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ L / u ^ d < b := by
  have h : Tendsto (fun t : ℝ ↦ L / t ^ d) (𝓝[<] 1) (𝓝 L) := by
    have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[<] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [Pi.div_def, one_pow, div_one] using
      (tendsto_const_nhds (x := L)).div (ht.pow d) (by simp)
  have hp : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t :=
    (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  exact (hp.and (eventually_mem_nhdsWithin.and (h.eventually_lt_const hb))).exists

private theorem laplace_rescale_limit {d : ℕ} {L u D : ℝ} (hu : 0 < u)
    (hl : Tendsto (fun v : ℝ ↦ v ^ d * ∫ x, exp (-v * F x) ∂μ) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun v : ℝ ↦ v ^ d * (exp (v * D) * ∫ x, exp (-(u * v) * F x) ∂μ))
      (𝓝[>] 0) (𝓝 (L / u ^ d)) := by
  have ht : Tendsto (fun v : ℝ ↦ v) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun v : ℝ ↦ u * v) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [mul_zero] using ht.const_mul u
    filter_upwards [eventually_mem_nhdsWithin] with v hv
    exact mul_pos hu hv
  have he : Tendsto (fun v : ℝ ↦ exp (v * D)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_mul, exp_zero, Function.comp_def] using
      (Real.continuous_exp.tendsto _).comp (ht.mul_const D)
  rw [← one_mul (L / u ^ d)]
  refine (he.mul ((hl.comp hs).div_const (u ^ d))).congr ?_
  intro v
  simp only [Function.comp_apply, mul_pow]
  field_simp

/-- A nonnegative potential with the same relative growth at infinity
as a shifted potential inherits exponential integrability at every
positive rate. This is available before taking any limit of integrals. -/
theorem integrable_exp_neg_of_ratio {c : ℝ} (hG : Measurable G) (hn : ∀ x, 0 ≤ G x)
    (hF : ∀ v : ℝ, 0 < v → Integrable (fun x ↦ exp (-v * F x)) μ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ A, ∀ x, A ≤ F x + c → |G x / (F x + c) - 1| ≤ ε)
    (v : ℝ) (hv : 0 < v) : Integrable (fun x ↦ exp (-v * G x)) μ := by
  obtain ⟨D,hD⟩ := affine_minorant_of_ratio hn h (show 0 < (1 : ℝ) / 2 by norm_num)
    (by norm_num)
  exact (laplace_majorant hG hF (by norm_num) hv hD).1

/-- Transfer the leading Laplace coefficient at zero, including when
d = 0. The relative growth hypothesis allows an arbitrary additive
shift c in the potential used for comparison. -/
theorem rescaled_potential_laplace {d : ℕ} {L c : ℝ} (hG : Measurable G)
    (hn : ∀ x, 0 ≤ G x) (hGF : ∀ x, G x ≤ F x)
    (hF : ∀ v : ℝ, 0 < v → Integrable (fun x ↦ exp (-v * F x)) μ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ A, ∀ x, A ≤ F x + c → |G x / (F x + c) - 1| ≤ ε)
    (hl : Tendsto (fun v : ℝ ↦ v ^ d * ∫ x, exp (-v * F x) ∂μ) (𝓝[>] 0) (𝓝 L)) :
    (∀ v : ℝ, 0 < v → Integrable (fun x ↦ exp (-v * G x)) μ) ∧
    Tendsto (fun v : ℝ ↦ v ^ d * ∫ x, exp (-v * G x) ∂μ) (𝓝[>] 0) (𝓝 L) := by
  have hi := integrable_exp_neg_of_ratio hG hn hF h
  refine ⟨hi, tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩⟩
  · filter_upwards [hl.eventually_const_lt hb, eventually_mem_nhdsWithin] with v ht hv
    have hv' : 0 < v := hv
    refine ht.trans_le (mul_le_mul_of_nonneg_left (integral_mono (hF v hv') (hi v hv') ?_)
      (pow_nonneg hv'.le d))
    exact fun x ↦ exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hGF x) (neg_nonpos.mpr hv'.le))
  obtain ⟨u,hu,hu',hub⟩ := exists_close_scale (d := d) hb
  obtain ⟨D,hD⟩ := affine_minorant_of_ratio hn h hu hu'
  filter_upwards [(laplace_rescale_limit (D := D) hu hl).eventually_lt_const hub,
    eventually_mem_nhdsWithin] with v ht hv
  have hv' : 0 < v := hv
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (laplace_majorant hG hF hu hv' hD).2
    (pow_nonneg hv'.le d)) ht

end LeanGeometry
