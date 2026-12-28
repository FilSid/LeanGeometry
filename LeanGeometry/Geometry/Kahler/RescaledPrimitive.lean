module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

/-! # Exponentially weighted primitives of decreasing potentials

For the rescaling in Xu–Zhang §3, splitting at a fixed large time
gives local uniform convergence of the primitives. The limit carries
an extra factor of the inverse shrinker scale.
-/

public section

namespace LeanGeometry.Kahler
open Real Filter Set Topology

private theorem weighted_integral_const {a : ℝ} (ha : 0 < a) (s u v c : ℝ) :
    2 * exp (-2 * a * s) * (∫ t in u..v, exp (2 * a * t) * c) =
      (exp (-2 * a * s) * exp (2 * a * v) - exp (-2 * a * s) * exp (2 * a * u)) * c / a := by
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_left exp (mul_pos zero_lt_two ha).ne',
    integral_exp, smul_eq_mul]
  ring

private theorem primitive_bounds {a s T : ℝ} (ha : 0 < a) (ht : 0 ≤ T) (hs : T ≤ s)
    {f : ℝ → ℝ} (hf : Continuous f) (hm : Antitone f) {c : ℝ} (hc : ∀ t, c ≤ f t) :
    let U := 2 * exp (-2 * a * s) * (∫ t in 0..s, exp (2 * a * t) * f t)
    let E := exp (-2 * a * s)
    (1 - E) * c / a ≤ U ∧ U ≤
      (E * exp (2 * a * T) - E) * f 0 / a + (1 - E * exp (2 * a * T)) * f T / a := by
  intro U E
  have hE : E * exp (2 * a * s) = 1 := by
    unfold E
    rw [← exp_add, show -2 * a * s + 2 * a * s = 0 by ring, exp_zero]
  have hw : Continuous (fun t : ℝ ↦ exp (2 * a * t)) := by fun_prop
  have hI (u v : ℝ) := (hw.mul hf).intervalIntegrable u v (μ := MeasureTheory.volume)
  have hJ (u v d : ℝ) : IntervalIntegrable (fun t ↦ exp (2 * a * t) * d)
      MeasureTheory.volume u v := (hw.mul continuous_const).intervalIntegrable u v
  have hp := mul_nonneg zero_le_two (exp_pos (-2 * a * s)).le
  constructor
  · have h := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (ht.trans hs)
      (hJ 0 s c) (hI 0 s) fun t _ ↦ mul_le_mul_of_nonneg_left (hc t) (exp_pos _).le) hp
    rw [weighted_integral_const ha, hE, mul_zero, exp_zero, mul_one] at h
    exact h
  have h (u v : ℝ) (hu : u ≤ v) := mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on hu (hI u v) (hJ u v (f u)) fun t htu ↦
      mul_le_mul_of_nonneg_left (hm htu.1) (exp_pos _).le) hp
  have h' := add_le_add (h 0 T ht) (h T s hs)
  rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals (hI 0 T) (hI T s),
    weighted_integral_const ha, weighted_integral_const ha, hE, mul_zero, exp_zero, mul_one] at h'
  exact h'

/-- For any positive scale, the primitives of a family of decreasing
potentials converge locally uniformly to the pointwise limit divided by
the scale. Separate continuity suffices. -/
theorem tendstoLocallyUniformly_rescaled_primitive {X : Type*} [TopologicalSpace X]
    {a : ℝ} (ha : 0 < a) {F : ℝ → X → ℝ} {G : X → ℝ}
    (hx : ∀ t, Continuous (F t)) (ht : ∀ x, Continuous (fun t ↦ F t x))
    (hm : ∀ x, Antitone (fun t ↦ F t x)) (hG : Continuous G)
    (hlim : ∀ x, Tendsto (fun t ↦ F t x) atTop (𝓝 (G x))) :
    TendstoLocallyUniformly
      (fun s x ↦ 2 * exp (-2 * a * s) * (∫ t in 0..s, exp (2 * a * t) * F t x))
      (fun x ↦ G x / a) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  let L := (atTop : Filter ℝ) ×ˢ 𝓝 x
  have hc (y : X) (s : ℝ) : G y ≤ F s y :=
    (hm y).le_of_tendsto (hlim y) s
  have he : Tendsto (fun p : ℝ × X ↦ exp (-2 * a * p.1)) L (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop (mul_pos zero_lt_two ha) (tendsto_fst (g := 𝓝 x)))
  have hg : Tendsto (fun p : ℝ × X ↦ G p.2) L (𝓝 (G x)) :=
    hG.continuousAt.tendsto.comp tendsto_snd
  have hf (t : ℝ) : Tendsto (fun p : ℝ × X ↦ F t p.2) L (𝓝 (F t x)) :=
    (hx t).continuousAt.tendsto.comp tendsto_snd
  refine Tendsto.mono_right ((hg.div_const a).prodMk_nhds ?_) (nhds_le_uniformity _)
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro d hd
    have hl := (((tendsto_const_nhds (x := (1 : ℝ))).sub he).mul hg).div_const a
    rw [sub_zero, one_mul] at hl
    filter_upwards [hl.eventually (lt_mem_nhds hd),
      (tendsto_fst (g := 𝓝 x)).eventually (eventually_ge_atTop (0 : ℝ))] with p hp hs
    exact lt_of_lt_of_le hp (primitive_bounds ha le_rfl hs (ht p.2) (hm p.2) (hc p.2)).1
  intro d hd
  obtain ⟨T,hT,hTd⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (((hlim x).div_const a).eventually (gt_mem_nhds hd))).exists
  have heT := he.mul_const (exp (2 * a * T))
  have hu := (((heT.sub he).mul (hf 0)).div_const a).add
    ((((tendsto_const_nhds (x := (1 : ℝ))).sub heT).mul (hf T)).div_const a)
  simp only [zero_mul, sub_zero, zero_div, one_mul, zero_add] at hu
  filter_upwards [hu.eventually (gt_mem_nhds hTd),
    (tendsto_fst (g := 𝓝 x)).eventually (eventually_ge_atTop T)] with p hp hs
  exact lt_of_le_of_lt (primitive_bounds ha hT hs (ht p.2) (hm p.2) (hc p.2)).2 hp

end LeanGeometry.Kahler
