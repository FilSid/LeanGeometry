module

public import LeanGeometry.GMT.QValued.Sobolev
import LeanGeometry.GMT.QValued.DLSBanachSegments
import LeanGeometry.GMT.QValued.DLSBanachKernel
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.Integral.NormRpow

/-! # Weighted pointwise Poincaré bound for a Lipschitz scalar probe

Scalar form of De Lellis–Spadaro, Lemma 4.11. The kernel is integrable
despite its pole. A bounded measurable majorant suffices, and can be
specified only up to an almost-everywhere equality on the ball.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal

variable {m : ℕ} {p r : ℝ} {c z : Source m} {w : Source m → ℝ}

/-- Integrability of the weighted energy density for a bounded majorant. -/
theorem dls_riesz_weight_integrable (hp : 0 ≤ p) (hz : z ∈ ball c r)
    (hw : AEStronglyMeasurable w (volume.restrict (ball c r)))
    {L : ℝ} (hb : ∀ᵐ x ∂volume.restrict (ball c r), 0 ≤ w x ∧ w x ≤ L) :
    IntegrableOn (fun y => ‖z-y‖ ^ (1 - (m : ℝ)) * w y ^ p) (ball c r) := by
  have hinc : ball c r ⊆ ball z (2*r) := by
    intro x hx
    rw [mem_ball, two_mul]
    exact (dist_triangle x c z).trans_lt (add_lt_add (mem_ball.mp hx)
      (by rw [dist_comm]; exact mem_ball.mp hz))
  have hs : -(Module.finrank ℝ (Source m) : ℝ) < 1 - m := by
    simp only [Source,finrank_euclideanSpace, Fintype.card_fin]
    linarith
  have hk := (TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hs z).mono_set hinc
  apply (Integrable.mul_const hk (L ^ p)).mono'
  · exact hk.aestronglyMeasurable.mul
      ((hw.aemeasurable.pow_const p).aestronglyMeasurable)
  filter_upwards [hb] with x hx
  simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg hx.1 _))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 hp)
    (Real.rpow_nonneg (norm_nonneg _) _)

private theorem segment_integrable {u : Source m → ℝ} {K : ℝ≥0}
    (hu : LipschitzWith K u) (hp : 0 ≤ p) (x z : Source m) :
    IntegrableOn (fun t : ℝ => ‖fderiv ℝ u (z + t • (x - z))‖ ^ p) (Ioc 0 1) := by
  have h : Measurable (fun t : ℝ => ‖fderiv ℝ u (z + t • (x - z))‖ ^ p) :=
    ((measurable_fderiv ℝ u).comp (by fun_prop : Measurable
      (fun t : ℝ => z + t • (x - z)))).norm.pow_const _
  refine Integrable.of_bound h.aestronglyMeasurable ((K : ℝ)^p) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hu) hp

/-- For a scalar Lipschitz function, the Lᵖ distance from its value at an
arbitrary point is bounded by a Riesz potential of its gradient majorant. -/
theorem dls_scalar_riesz_bound (hp : 1 ≤ p) (hm : p < m) (hz : z ∈ ball c r)
    {u : Source m → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u)
    (hw : AEStronglyMeasurable w (volume.restrict (ball c r)))
    {L : ℝ} (hb : ∀ᵐ x ∂volume.restrict (ball c r), ‖fderiv ℝ u x‖ ≤ w x ∧ w x ≤ L) :
    ∫ x in ball c r, |u x - u z| ^ p ≤
      (2 : ℝ) ^ (p + m - 1) / (m - 1) * r ^ (p + m - 1) *
        ∫ y in ball c r, ‖z-y‖ ^ (1 - (m : ℝ)) * w y ^ p := by
  have hm1 := hp.trans_lt hm
  have hp0 := zero_le_one.trans hp
  have hr := lt_of_le_of_lt dist_nonneg (mem_ball.mp hz)
  have hD : ∀ x ∈ ball c r, ‖z - x‖ < 2*r := by
    intro x hx
    rw [← dist_eq_norm,two_mul]
    exact (dist_triangle z c x).trans_lt (add_lt_add (mem_ball.mp hz)
      (by rw [dist_comm]; exact mem_ball.mp hx))
  have hL := dls_riesz_weight_integrable hp0 hz hw (L := L)
    (hb.mono fun x hx => ⟨(norm_nonneg _).trans hx.1,hx.2⟩)
  have hnn : 0 ≤ᵐ[volume.restrict (ball c r)]
      fun y => ‖z-y‖ ^ (1 - (m : ℝ)) * w y ^ p :=
    hb.mono fun x hx => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg ((norm_nonneg _).trans hx.1) _)
  have hcoeff : (2 : ℝ) ^ (p + m - 1) / (m - 1) * r ^ (p + m - 1) =
      (2*r)^p * ((2*r)^((m : ℝ)-1) / (m-1)) := by
    rw [add_sub_assoc,Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_add hr,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
    ring
  have hli : IntegrableOn (fun x => |u x - u z| ^ p) (ball c r) :=
    ((show Continuous (fun x => |u x - u z| ^ p) from
      (hu.continuous.sub continuous_const).abs.rpow_const (fun _ => Or.inr hp0)).continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  let G (y : Source m) := ENNReal.ofReal (‖fderiv ℝ u y‖ ^ p)
  have hG : Measurable G :=
    ENNReal.measurable_ofReal.comp ((measurable_fderiv ℝ u).norm.pow_const p)
  have hd0 := sub_pos.mpr hm1
  rw [hcoeff,mul_assoc]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (mul_nonneg
    (by positivity) (integral_nonneg_of_ae hnn)))).mp
  rw [ofReal_integral_eq_lintegral_ofReal hli (.of_forall fun _ =>
        Real.rpow_nonneg (abs_nonneg _) _),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hL hnn]
  calc
    _ ≤ ENNReal.ofReal ((2*r)^p) *
        ∫⁻ x in ball c r, ∫⁻ t in Ioc (0 : ℝ) 1, G (z + t • (x - z)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (dls_scalar_segment_rpow hu z hp)] with x hx hseg
      have hd : ‖x-z‖ ≤ 2*r := by rw [norm_sub_rev]; exact (hD x hx).le
      refine (ENNReal.ofReal_le_ofReal (hseg.trans
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hd hp0)
          (integral_nonneg fun t => Real.rpow_nonneg (norm_nonneg _) _)))).trans ?_
      rw [ENNReal.ofReal_mul (by positivity),
        ofReal_integral_eq_lintegral_ofReal (segment_integrable hu hp0 x z)
          (.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    _ ≤ _ := by
      apply mul_le_mul_right _ _
      apply (dls_segment_kernel_bound hm1 hG measurableSet_ball (convex_ball c r) hz hD).trans
      apply mul_le_mul_right _ _
      apply lintegral_mono_ae
      filter_upwards [hb] with x hx
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (norm_nonneg _) hx.1 hp0)) _

end LeanGeometry.QValued
