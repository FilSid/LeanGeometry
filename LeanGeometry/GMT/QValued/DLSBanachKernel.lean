module

public import LeanGeometry.GMT.QValued.Sobolev
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrating over radial segments

A Fubini and dilation argument for Lemma 4.11, avoiding a surface measure
parametrization. At parameter t, the image of a convex set lies in its
intersection with a ball of radius t D around the pole. Integrating the
Jacobian t⁻ᵐ over the admissible parameters gives the Riesz kernel.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric
open scoped ENNReal

variable {m : ℕ} {D : ℝ} {z : Source m} {Ω : Set (Source m)}

private theorem segment_time_bound (hm : 1 < (m : ℝ)) (hD : 0 < D) {d : ℝ} (hd : 0 < d) :
    ∫⁻ t in Ioc (0 : ℝ) 1, (if d < t * D then ENNReal.ofReal ((t ^ m)⁻¹) else 0) ≤
    ENNReal.ofReal (D ^ ((m : ℝ) - 1) / (m - 1)) * ENNReal.ofReal (d ^ (1 - (m : ℝ))) := by
  let a := d / D
  have ha : 0 < a := div_pos hd hD
  have he : ∫⁻ t in Ioc (0 : ℝ) 1, (if d < t * D then ENNReal.ofReal ((t ^ m)⁻¹) else 0) =
      ∫⁻ t in Ioc (0 : ℝ) 1, (Ioi a).indicator (fun s => ENNReal.ofReal (s ^ (-(m : ℝ)))) t := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hta : t ∈ Ioi a ↔ d < t * D := div_lt_iff₀ hD
    simp only [Set.indicator, hta, Real.rpow_neg ht.1.le, Real.rpow_natCast]
  rw [he,setLIntegral_indicator measurableSet_Ioi]
  apply (lintegral_mono_set inter_subset_left).trans
  have hi : IntegrableOn (fun t : ℝ => t ^ (-(m : ℝ))) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ha
  have hn : 0 ≤ᵐ[volume.restrict (Ioi a)] fun t : ℝ => t ^ (-(m : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (ha.trans ht).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Ioi_rpow_of_lt (by linarith) ha,
    ← ENNReal.ofReal_mul (by have := sub_pos.mpr hm; positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [a]
  rw [show -(m : ℝ) + 1 = 1 - m by ring, Real.div_rpow hd.le hD.le,
    show D ^ (1 - (m : ℝ)) = (D ^ ((m : ℝ) - 1))⁻¹ by
      rw [← Real.rpow_neg hD.le,neg_sub],div_inv_eq_mul]
  rw [show 1 - (m : ℝ) = -((m : ℝ) - 1) by ring,neg_div_neg_eq]
  exact le_of_eq (by ring)

private theorem segment_dilation {g : Source m → ℝ≥0∞} (hg : Measurable g)
    (z : Source m) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x, g (z + t • (x - z)) = ENNReal.ofReal ((t ^ m)⁻¹) * ∫⁻ y, g y := by
  have h := lintegral_sub_right_eq_self (μ := volume) (fun v => g (z + t • v)) z
  have h' := lintegral_map (μ := volume) (show Measurable (fun y => g (z + y)) by fun_prop)
    (show Measurable (fun v : Source m => t • v) by fun_prop)
  have hfin : Module.finrank ℝ (Source m) = m := by simp [Source]
  rw [h,← h',Measure.map_addHaar_smul _ ht.ne',hfin,abs_of_pos (by positivity),
    lintegral_smul_measure,lintegral_add_left_eq_self g z,smul_eq_mul]

private theorem segment_slice_bound {g : Source m → ℝ≥0∞} (hg : Measurable g)
    (hΩ : MeasurableSet Ω) (hcv : Convex ℝ Ω) (hz : z ∈ Ω)
    (hD : ∀ x ∈ Ω, ‖z - x‖ < D) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∫⁻ x in Ω, g (z + t • (x - z)) ≤
      ∫⁻ y in Ω, (if ‖z-y‖ < t * D then ENNReal.ofReal ((t ^ m)⁻¹) else 0) * g y := by
  let G (y : Source m) := if ‖z-y‖ < t * D then g y else 0
  have hG : Measurable G :=
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) hg measurable_const
  calc
    _ = ∫⁻ x in Ω, Ω.indicator G (z + t • (x - z)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hΩ] with x hx
      have hlt : ‖z - (z + t • (x - z))‖ < t * D := by
        rw [show z - (z + t • (x - z)) = -(t • (x-z)) by abel,
          norm_neg, norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,norm_sub_rev]
        exact mul_lt_mul_of_pos_left (hD x hx) ht.1
      simp only [indicator_of_mem (hcv.add_smul_sub_mem hz hx ⟨ht.1.le,ht.2⟩), G, ite_eq_left hlt]
    _ ≤ ∫⁻ x, Ω.indicator G (z + t • (x - z)) :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [segment_dilation (hG.indicator hΩ) z ht.1,lintegral_indicator hΩ,
        ← lintegral_const_mul _ hG]
      exact lintegral_congr (fun y => by by_cases h : ‖z-y‖ < t * D <;> simp [G,h])

/-- Riesz estimate for the integral of a nonnegative weight along
segments from any interior point of a bounded convex set. -/
theorem dls_segment_kernel_bound (hm : 1 < (m : ℝ)) {g : Source m → ℝ≥0∞} (hg : Measurable g)
    (hΩ : MeasurableSet Ω) (hcv : Convex ℝ Ω) (hz : z ∈ Ω) (hD : ∀ x ∈ Ω, ‖z - x‖ < D) :
    ∫⁻ x in Ω, ∫⁻ t in Ioc (0 : ℝ) 1, g (z + t • (x - z)) ≤
      ENNReal.ofReal (D ^ ((m : ℝ) - 1) / (m - 1)) *
        ∫⁻ y in Ω, ENNReal.ofReal (‖z - y‖ ^ (1 - (m : ℝ))) * g y := by
  have hpos : 0 < D := (norm_nonneg _).trans_lt (hD z hz)
  have hmp : 0 < m := by exact_mod_cast zero_lt_one.trans hm
  let : NeZero m := ⟨hmp.ne'⟩
  have hne : ∀ᵐ y : Source m ∂volume, y ≠ z := by
    rw [ae_iff]
    simp
  have hg' : Measurable (Function.uncurry fun (x : Source m) (t : ℝ) =>
      g (z + t • (x - z))) := hg.comp (by fun_prop)
  let K (t : ℝ) (y : Source m) :=
    (if ‖z-y‖ < t * D then ENNReal.ofReal ((t ^ m)⁻¹) else 0) * g y
  have hK : Measurable (Function.uncurry K) :=
    (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
      (by fun_prop) measurable_const).mul (hg.comp measurable_snd)
  rw [lintegral_lintegral_swap hg'.aemeasurable]
  calc
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in Ω, K t y :=
      setLIntegral_mono' measurableSet_Ioc (fun _ ht => segment_slice_bound hg hΩ hcv hz hD ht)
    _ ≤ _ := by
      rw [lintegral_lintegral_swap hK.aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae hne] with y hy
      have hd : 0 < ‖z-y‖ := norm_sub_pos_iff.mpr hy.symm
      have hm' : Measurable (fun t : ℝ =>
          if ‖z-y‖ < t * D then ENNReal.ofReal ((t ^ m)⁻¹) else 0) :=
        Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
          (by fun_prop) measurable_const
      unfold K
      rw [lintegral_mul_const _ hm',← mul_assoc]
      exact mul_le_mul_left (segment_time_bound hm hpos hd) _

end LeanGeometry.QValued
