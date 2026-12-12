module

public import LeanGeometry.GMT.QValued.Sobolev
public import TauCeti.Analysis.Sobolev.Trace.Extension
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrating the norm of a Sobolev jet along unit normal segments

For all 1 ≤ p < ∞ this operation decreases the Lᵖ norm. Consequently a
sequence converging strongly in Lᵖ admits a subsequence converging in
L¹ along almost every normal segment, including at p = 1.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Set Topology TauCeti TopologicalSpace
open scoped Distributions ENNReal Gradient

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
local notation "H" => WithLp 2 (ℝ × E)
local notation "U" => normalHalfSpace (E := E) 0
local notation "I" => Ioc (0 : ℝ) 1
local notation "Test" => 𝓓((⊤ : Opens H), ℝ)

variable {G : Type*} [NormedAddCommGroup G] {f : WithLp 2 (ℝ × E) → G}

/-- Normal integral of a norm over a unit-height strip. -/
@[expose] def dlsFlatAverage (f : H → G) (y : E) : ℝ :=
  ∫ t in I, ‖f (WithLp.toLp 2 (t,y))‖

private lemma normal_strip_measure :
    (volume.restrict I).prod (volume : Measure E) ≤ volume := by
  rw [Measure.volume_eq_prod]
  have h := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure E)) I univ
  rw [Measure.restrict_univ] at h
  rw [h]
  exact Measure.restrict_le_self

omit [Fact (1 ≤ p)] in
private lemma strip_mem (hf : MemLp f p volume) :
    MemLp (f ∘ WithLp.toLp 2) p ((volume.restrict I).prod (volume : Measure E)) :=
  (hf.comp_measurePreserving (WithLp.volume_preserving_toLp ℝ E)).mono_measure normal_strip_measure

/-- On almost every vertical segment both the value and the norm are integrable. -/
theorem dls_slice_integrable (hp : p ≠ ∞) (hf : MemLp f p volume) :
    ∀ᵐ y ∂volume, IntegrableOn (fun t => f (WithLp.toLp 2 (t,y))) I volume := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 := (zero_lt_one.trans_le hp1).ne'
  have h := strip_mem hf
  filter_upwards [h.aestronglyMeasurable.prodMk_right,
    (h.integrable_norm_rpow hp0 hp).prod_left_ae] with y hy hi
  refine MemLp.integrable hp1 ?_
  apply (memLp_norm_rpow_iff hy hp0 hp).mp
  rw [ENNReal.div_self hp0 hp,memLp_one_iff_integrable]
  exact hi

/-- The normal average is a contraction from the ambient Lᵖ norm. -/
theorem dls_flat_average_le (hp : p ≠ ∞) (hf : MemLp f p volume) :
    eLpNorm (dlsFlatAverage f) p volume ≤ eLpNorm f p volume := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 := (zero_lt_one.trans_le hp1).ne'
  have hp' := ENNReal.toReal_pos hp0 hp
  let : IsProbabilityMeasure (volume.restrict I) := ⟨by simp [Real.volume_Ioc]⟩
  let F := f ∘ WithLp.toLp 2
  have hF := (strip_mem hf).aestronglyMeasurable
  have hm : AEStronglyMeasurable (dlsFlatAverage f) volume :=
    hF.norm.prod_swap.integral_prod_right'
  have hle : eLpNorm F p ((volume.restrict I).prod (volume : Measure E)) ≤ eLpNorm f p volume :=
    (eLpNorm_mono_measure _ normal_strip_measure).trans_eq
      (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (WithLp.volume_preserving_toLp ℝ E))
  apply le_trans _ hle
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hF,
    lintegral_prod_symm _ (hF.enorm.pow_const _)]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  apply lintegral_mono_ae
  filter_upwards [hF.prodMk_right] with y hy
  have h := (enorm_integral_le_lintegral_enorm (μ := volume.restrict I)
    (fun t => ‖F (t,y)‖)).trans (lintegral_enorm_le_eLpNorm_one.trans
      (eLpNorm_le_eLpNorm_of_exponent_le hp1))
  rw [eLpNorm_norm _ hy,eLpNorm_eq_eLpNorm' hp0 hp hy] at h
  change ‖dlsFlatAverage f y‖ₑ ^ p.toReal ≤ ∫⁻ t in I, ‖F (t,y)‖ₑ ^ p.toReal
  rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hp']
  exact ENNReal.rpow_le_rpow h hp'.le

/-- Strong convergence to zero yields L¹ convergence to zero along almost
every unit segment after a subsequence, including when p = 1. -/
theorem dls_flat_average_subseq (hp : p ≠ ∞) {u : ℕ → H → G}
    (hu : ∀ k, MemLp (u k) p volume)
    (ht : Tendsto (fun k => eLpNorm (u k) p volume) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ y ∂volume,
      Tendsto (fun k => dlsFlatAverage (u (σ k)) y) atTop (𝓝 0) := by
  have ht' : Tendsto (fun k => eLpNorm (dlsFlatAverage (u k)) p volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun k => dls_flat_average_le hp (hu k))
  have hm : TendstoInMeasure volume (fun k => dlsFlatAverage (u k)) atTop (0 : E → ℝ) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := p) (zero_lt_one.trans_le Fact.out).ne'
    simpa only [sub_zero] using ht'
  exact hm.exists_seq_tendsto_ae

end LeanGeometry.QValued
