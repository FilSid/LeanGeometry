module

public import LeanGeometry.GMT.QValued.DLSApproxTruncation
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! # Measure bounds and vanishing tails for intrinsic truncations -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Metric Set Topology Module TopologicalSpace
open TauCeti
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {p : ℝ≥0∞} {Ω : Set (Source m)}
    {u : DLSProbeData Ω p} {A : ℝ≥0}
local notation "ν" => volume.restrict Ω

variable {B : ℝ≥0 → Set (Source m)}

/-- Weak-type estimate and vanishing scaled tail for any set family
whose volume is controlled by the maximal bad set. -/
theorem dls_scaled_tail (ho : IsOpen Ω) (hp : 1 ≤ p) (ht : p ≠ ∞)
    (hb : ∀ t, ν (B t) ≤ (A : ℝ≥0∞) * volume (dlsMaximalBad u t)) :
    (∀ t : ℝ≥0, (t : ℝ≥0∞)^p.toReal * ν (B t) ≤
      ((A : ℝ≥0∞) * 4^m) * ‖dlsDerivativeSize u‖ₑ^p.toReal) ∧
    Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞)^p.toReal * ν (B t)) atTop (𝓝 0) := by
  let G := Ω.indicator (dlsDerivativeSize u)
  have hg : MemLp G p volume := (memLp_indicator_iff_restrict
    ho.measurableSet.nullMeasurableSet).mpr (Lp.memLp _)
  have H (t : ℝ≥0) : (t : ℝ≥0∞)^p.toReal * ν (B t) ≤
      (A : ℝ≥0∞) * ((t : ℝ≥0∞)^p.toReal * volume (dlsMaximalBad u t)) := by
    rw [mul_left_comm]
    exact mul_le_mul_right (hb t) _
  constructor
  · intro t
    rw [Lp.eNorm_def,← eLpNorm_indicator_eq_eLpNorm_restrict
      ho.measurableSet.nullMeasurableSet,mul_assoc]
    refine (H t).trans (mul_le_mul_right ?_ _)
    simpa only [Source,finrank_euclideanSpace_fin,dlsMaximalBad,G] using dls_maximal_weak_p hp ht hg t
  · have hlim := ENNReal.Tendsto.const_mul (a := (A : ℝ≥0∞))
      (dls_maximal_little_o_p hp ht hg) (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) H

/-- At p = ∞ the exceptional set is null for every sufficiently large t. -/
theorem dls_tail_top {u : DLSProbeData Ω ∞} (ho : IsOpen Ω)
    (hb : ∀ t, ν (B t) ≤ (A : ℝ≥0∞) * volume (dlsMaximalBad u t))
    (t : ℝ≥0) (ht : ‖dlsDerivativeSize u‖ₑ ≤ (t : ℝ≥0∞)) :
    ν (B t) = 0 := by
  let G := Ω.indicator (dlsDerivativeSize u)
  have hg : MemLp G ∞ volume := (memLp_indicator_iff_restrict
    ho.measurableSet.nullMeasurableSet).mpr (Lp.memLp _)
  rw [Lp.eNorm_def,← eLpNorm_indicator_eq_eLpNorm_restrict ho.measurableSet.nullMeasurableSet,
    eLpNorm_exponent_top hg.aestronglyMeasurable] at ht
  have h : dlsMaximalBad u t = ∅ := eq_empty_of_forall_notMem fun x =>
    not_lt.mpr ((maximalFunction_le_eLpNormEssSup volume G x).trans ht)
  exact nonpos_iff_eq_zero.mp ((hb t).trans_eq (by rw [h,measure_empty,mul_zero]))

/-- Local Lᵖ norm on a possibly nonmeasurable set. -/
@[expose] def dlsOnNorm {X : Type*} [MeasurableSpace X] (p : ℝ≥0∞) (μ : Measure X)
    (B : Set X) (g : X → ℝ) := (eLpNorm g p (μ.restrict B)).toReal

/-- Simultaneous control of the Lᵖ mass of the constant truncation
height, and absolute continuity of the Lᵖ norm on every exceptional set. -/
theorem dls_truncation_tails (ho : IsOpen Ω) (hp : 1 ≤ p) (hA : 1 ≤ A)
    (hb : ∀ t, ν (B t) ≤ (A : ℝ≥0∞) * volume (dlsMaximalBad u t)) :
    (∀ t : ℝ≥0, (t : ℝ) * dlsOnNorm p ν (B t) (fun _ => 1) ≤
      ((A : ℝ) * 4^m) * ‖dlsDerivativeSize u‖) ∧
    Tendsto (fun t : ℝ≥0 => (t : ℝ) * dlsOnNorm p ν (B t) (fun _ => 1)) atTop (𝓝 0) ∧
    (∀ g : Source m → ℝ, MemLp g p ν →
      Tendsto (fun t => dlsOnNorm p ν (B t) g) atTop (𝓝 0)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have h1 : 1 ≤ (A : ℝ≥0∞) * 4^m :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hA) (one_le_pow₀ (by norm_num))
  rcases eq_or_ne p ∞ with rfl|ht
  · have hzero (t : ℝ≥0) (h : ‖dlsDerivativeSize u‖ₑ ≤ (t : ℝ≥0∞))
        (g : Source m → ℝ) : dlsOnNorm ∞ ν (B t) g = 0 := by
      rw [dlsOnNorm,Measure.restrict_eq_zero.mpr (dls_tail_top ho hb t h)]
      simp
    have hev : ∀ᶠ t : ℝ≥0 in atTop, ‖dlsDerivativeSize u‖ₑ ≤ (t : ℝ≥0∞) := by
      filter_upwards [eventually_ge_atTop ‖dlsDerivativeSize u‖₊] with t ht
      exact ENNReal.coe_le_coe.mpr ht
    refine ⟨fun t => ?_, tendsto_const_nhds.congr' ?_,fun g _ => tendsto_const_nhds.congr' ?_⟩
    · rcases le_or_gt ‖dlsDerivativeSize u‖ₑ (t : ℝ≥0∞) with h|h
      · rw [hzero t h,mul_zero]; positivity
      have hn : dlsOnNorm ∞ ν (B t) (fun _ => 1) ≤ 1 := by
        have hs : eLpNorm (fun _ : Source m => (1 : ℝ)) ∞ ((ν).restrict (B t)) ≤ 1 := by
          rw [eLpNorm_exponent_top aestronglyMeasurable_const]
          simpa using eLpNormEssSup_le_of_ae_bound (μ := (ν).restrict (B t))
            (f := fun _ => (1 : ℝ)) (C := 1) (ae_of_all _ fun _ => by simp)
        simpa [dlsOnNorm] using ENNReal.toReal_mono ENNReal.one_ne_top hs
      have ht' : (t : ℝ) ≤ ‖dlsDerivativeSize u‖ := by
        simpa using ENNReal.toReal_mono (by finiteness) h.le
      exact (mul_le_of_le_one_right t.coe_nonneg hn).trans
        (ht'.trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
          (by exact_mod_cast hA) (one_le_pow₀ (by norm_num)))))
    · filter_upwards [hev] with t ht
      rw [hzero t ht,mul_zero]
    · filter_upwards [hev] with t ht using (hzero _ ht g).symm
  obtain ⟨hw,hl⟩ := dls_scaled_tail ho hp ht hb
  have hp' := ENNReal.toReal_pos hp0 ht
  let F (t : ℝ≥0) := (t : ℝ≥0∞)^p.toReal * ν (B t)
  have he (t : ℝ≥0) :
      (F t ^ p.toReal⁻¹).toReal = (t : ℝ) * dlsOnNorm p ν (B t) (fun _ => 1) := by
    rw [dlsOnNorm,eLpNorm_const' _ hp0 ht,Measure.restrict_apply_univ,
      eNorm_one,one_mul,one_div]
    unfold F
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp'.le),
      ENNReal.rpow_rpow_inv hp'.ne', ENNReal.toReal_mul, ENNReal.coe_toReal]
  refine ⟨fun t => ?_,?_,fun g hg => ?_⟩
  · rw [← he]
    have hh := ENNReal.rpow_le_rpow (hw t) (inv_nonneg.mpr hp'.le)
    rw [ENNReal.mul_rpow_of_nonneg ((A : ℝ≥0∞) * 4^m) _ (inv_nonneg.mpr hp'.le),
      ENNReal.rpow_rpow_inv hp'.ne'] at hh
    have hq : p.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀
      (by simpa using ENNReal.toReal_mono ht hp)
    have hC := (ENNReal.rpow_le_rpow_of_exponent_le h1 hq).trans_eq (ENNReal.rpow_one _)
    have hh' := hh.trans (mul_le_mul_left hC _)
    simpa [F,Lp.norm_def,Lp.eNorm_def] using ENNReal.toReal_mono (by finiteness) hh'
  · have hh := hl.ennrpow_const p.toReal⁻¹
    rw [ENNReal.zero_rpow_of_pos (inv_pos.mpr hp')] at hh
    simp_rw [← he]
    simpa only [Function.comp_def,ENNReal.toReal_zero,F] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hh
  · have hμ : Tendsto (fun t => ν (B t)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht'
      exact le_mul_of_one_le_left' (ENNReal.one_le_rpow (by exact_mod_cast ht') hp')
    have hh := (hg.tendsto_eLpNorm_restrict_zero hp ht).comp hμ
    have hlim : Tendsto (fun t => eLpNorm g p ((ν).restrict (B t))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
        (fun _ => zero_le) (fun t => le_iSup₂_of_le (B t) le_rfl le_rfl)
    simpa only [Function.comp_def,ENNReal.toReal_zero,dlsOnNorm] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim

end LeanGeometry.QValued
