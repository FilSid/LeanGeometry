module

public import TauCeti.MeasureTheory.Integral.MaximalFunction
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Tails of the Hardy–Littlewood maximal function for DLS (4.6) and (4.8)

Apply the weak (1,1) estimate to the p-th power. This avoids constants
depending on p in the exceptional-set estimate. A truncation of the
integrand gives the vanishing tail, including at p = 1.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti MeasureTheory Filter Metric Set Topology Module
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [BorelSpace E] in
private theorem cutoff_tail (g : E → ℝ≥0∞) (t : ℝ≥0∞) :
    {x | t < maximalFunction μ g x} ⊆
      {x | t/2 < maximalFunction μ ({y | t/2 < g y}.indicator g) x} := by
  intro x hx
  change t < maximalFunction μ g x at hx
  change t/2 < maximalFunction μ ({y | t/2 < g y}.indicator g) x
  by_contra h
  apply not_le.mpr hx
  apply maximalFunction_le
  intro r hr
  have hb := (setLAverage_le_maximalFunction μ ({y | t/2 < g y}.indicator g) x hr).trans
    (le_of_not_gt h)
  have h0 := (measure_ball_pos μ x hr).ne'
  have hfin := measure_ball_lt_top (μ := μ) (x := x) (r := r)
  simp only [setLAverage_eq, enorm_eq_self, ENNReal.div_le_iff h0 hfin.ne] at hb ⊢
  calc
    _ ≤ ∫⁻ y in ball x r, t/2 + {z | t/2 < g z}.indicator g y ∂μ := by
      apply lintegral_mono
      intro y
      dsimp only
      by_cases hy : t/2 < g y
      · rw [indicator_of_mem (show y ∈ {z | t/2 < g z} from hy)]; exact le_add_self
      · exact (le_of_not_gt hy).trans le_self_add
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ]
      exact (add_le_add le_rfl hb).trans_eq (by rw [← add_mul, ENNReal.add_halves])

/-- Vanishing weak-L¹ tail of the maximal function of any L¹ density. -/
theorem dls_maximal_little_o {g : E → ℝ≥0∞} (hg : AEMeasurable g μ)
    (hi : (∫⁻ x, g x ∂μ) ≠ ∞) :
    Tendsto (fun t => t * μ {x | t < maximalFunction μ g x}) (𝓝 ∞) (𝓝 0) := by
  let F (t : ℝ≥0∞) := {y | t/2 < g y}.indicator g
  have hlim : Tendsto (fun t => ∫⁻ y, F t y ∂μ) (𝓝 ∞) (𝓝 0) := by
    have h : Tendsto (fun t => ∫⁻ y, F t y ∂μ) (𝓝 ∞) (𝓝 (∫⁻ _ : E, (0 : ℝ≥0∞) ∂μ)) := by
      apply tendsto_lintegral_filter_of_dominated_convergence' g
      · exact Eventually.of_forall fun t =>
          hg.indicator₀ (nullMeasurableSet_lt aemeasurable_const hg)
      · exact Eventually.of_forall fun t => Eventually.of_forall fun y =>
          indicator_le_self _ _ _
      · exact hi
      filter_upwards [ae_lt_top' hg hi] with y hy
      have h2 : Tendsto (fun t : ℝ≥0∞ => t/2) (𝓝 ∞) (𝓝 ∞) := by
        simpa [ENNReal.top_div_of_ne_top] using ENNReal.Tendsto.div_const (b := 2)
          (tendsto_id (α := ℝ≥0∞) (x := 𝓝 ∞)) (Or.inr (by simp))
      apply tendsto_const_nhds.congr'
      filter_upwards [h2.eventually (lt_mem_nhds hy)] with t ht
      exact (indicator_of_notMem (show y ∉ {z | t/2 < g z} from not_lt.mpr (le_of_lt ht)) g).symm
    simpa using h
  have h4 := ENNReal.Tendsto.const_mul (a := 4 ^ finrank ℝ E) hlim
    (Or.inr (by finiteness))
  rw [mul_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto _ _ (𝓝 (0 : ℝ≥0∞)) from by
      simpa only [zero_add] using h4.add h4) (fun _ => zero_le) ?_
  intro t
  have h := mul_measure_lt_maximalFunction_le μ (F t) (t/2)
  simp only [enorm_eq_self] at h
  have H := (mul_le_mul_right (measure_mono (cutoff_tail (μ := μ) g t)) _).trans h
  exact (congrArg (· * μ {x | t < maximalFunction μ g x}) (ENNReal.add_halves t)).symm.trans_le
    (by rw [add_mul]; exact add_le_add H H)

variable {p : ℝ≥0∞} {g : E → ℝ}

omit [BorelSpace E] in
private theorem maximal_pow (hp : 1 ≤ p) (hpt : p ≠ ∞) (hg : MemLp g p μ) (t : ℝ≥0∞) :
    {x | t < maximalFunction μ g x} ⊆
      {x | t^p.toReal < maximalFunction μ (fun y => ‖g y‖ₑ^p.toReal) x} := by
  intro x hx
  change t < maximalFunction μ g x at hx
  change t^p.toReal < maximalFunction μ (fun y => ‖g y‖ₑ^p.toReal) x
  contrapose! hx
  apply maximalFunction_le
  intro r hr
  have h0 := (measure_ball_pos μ x hr).ne'
  have ht := (measure_ball_lt_top (μ := μ) (x := x) (r := r)).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp' := ENNReal.toReal_pos hp0 hpt
  have hm := hg.aestronglyMeasurable.restrict (s := ball x r)
  have hh := (setLAverage_le_maximalFunction μ (fun y => ‖g y‖ₑ^p.toReal) x hr).trans hx
  simp only [setLAverage_eq, enorm_eq_self, ENNReal.div_le_iff h0 ht] at hh ⊢
  rw [← eLpNorm_one_eq_lintegral_enorm hm]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hm).trans ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hm,
    Measure.restrict_apply_univ, ENNReal.toReal_one, div_one, one_div]
  refine (mul_le_mul_left (ENNReal.rpow_le_rpow hh (inv_nonneg.mpr hp'.le)) _).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp'.le), ENNReal.rpow_rpow_inv hp'.ne',
    mul_assoc, ← ENNReal.rpow_add _ _ h0 ht, add_sub_cancel, ENNReal.rpow_one]

/-- The exceptional set estimate has a dimensional constant independent of p. -/
theorem dls_maximal_weak_p (hp : 1 ≤ p) (hpt : p ≠ ∞) (hg : MemLp g p μ) (t : ℝ≥0∞) :
    t ^ p.toReal * μ {x | t < maximalFunction μ g x} ≤
      4 ^ finrank ℝ E * eLpNorm g p μ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hg.aestronglyMeasurable, one_div,
    ENNReal.rpow_inv_rpow (ENNReal.toReal_pos hp0 hpt).ne']
  exact (mul_le_mul_right (measure_mono (maximal_pow hp hpt hg t)) _).trans
    (mul_measure_lt_maximalFunction_le μ (fun y => ‖g y‖ₑ^p.toReal) (t^p.toReal))

/-- The scaled measures tend to zero for fixed g, including the endpoint p = 1. -/
theorem dls_maximal_little_o_p (hp : 1 ≤ p) (hpt : p ≠ ∞) (hg : MemLp g p μ) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ p.toReal * μ {x | t < maximalFunction μ g x})
      atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp' := ENNReal.toReal_pos hp0 hpt
  have h : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ p.toReal) atTop (𝓝 ∞) := by
    have ht := ENNReal.tendsto_ofReal_atTop.comp ((tendsto_rpow_atTop hp').comp
      (NNReal.tendsto_coe_atTop.mpr (tendsto_id (α := ℝ≥0) (x := atTop))))
    simpa only [Function.comp_def, id_eq, ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hp'.le,
      ENNReal.ofReal_coe_nnreal] using ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((dls_maximal_little_o (hg.aestronglyMeasurable.aemeasurable.enorm.pow_const p.toReal)
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hpt hg.eLpNorm_lt_top).ne).comp h)
    (fun _ => zero_le) (fun t => mul_le_mul_right (measure_mono (maximal_pow hp hpt hg t)) _)

end LeanGeometry.QValued
