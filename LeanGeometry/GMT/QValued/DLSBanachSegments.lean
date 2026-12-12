module

public import LeanGeometry.GMT.QValued.Sobolev
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Absolute continuity along segments from one fixed point

De Lellis–Spadaro, Lemma 4.11, equation (4.24). We apply the scalar
estimate to the distance from the fixed value of the Q-valued map.
The exceptional set of endpoints may depend on the base point.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter
open scoped NNReal ENNReal

variable {m : ℕ} {K : ℝ≥0} {u : Source m → ℝ}

private theorem ae_diff_segment (hu : LipschitzWith K u) (z : Source m) :
    ∀ᵐ x ∂volume, ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      DifferentiableAt ℝ u (z + t • (x - z)) := by
  have hm : MeasurableSet {q : Source m × ℝ |
      DifferentiableAt ℝ u (z + q.2 • (q.1 - z))} :=
    (show Measurable (fun q : Source m × ℝ => z + q.2 • (q.1 - z)) by fun_prop)
      (measurableSet_of_differentiableAt ℝ u)
  apply (Measure.ae_ae_comm (p := fun (x : Source m) (t : ℝ) =>
    DifferentiableAt ℝ u (z + t • (x - z))) hm).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have h := (quasiMeasurePreserving_add_left volume z).ae
    (hu.ae_differentiableAt (μ := volume))
  have h' := (Measure.quasiMeasurePreserving_smul (volume : Measure (Source m)) ht.1.ne').ae h
  simpa only [sub_eq_add_neg] using (quasiMeasurePreserving_add_right volume (-z)).ae h'

/-- Scalar line-segment bound with Jensen's inequality for any real p ≥ 1. -/
theorem dls_scalar_segment_rpow (hu : LipschitzWith K u) (z : Source m) {p : ℝ} (hp : 1 ≤ p) :
    ∀ᵐ x ∂volume, |u x - u z| ^ p ≤ ‖x - z‖ ^ p *
      ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (z + t • (x - z))‖ ^ p := by
  filter_upwards [ae_diff_segment hu z] with x hx
  let γ (t : ℝ) := z + t • (x - z)
  let g (t : ℝ) := ‖fderiv ℝ u (γ t)‖
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  have hγ : LipschitzWith ‖x - z‖₊ γ := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    dsimp only [γ]
    rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,dist_eq_norm,coe_nnNorm,mul_comm]
  have hac : AbsolutelyContinuousOnInterval (u ∘ γ) 0 1 :=
    (hu.comp hγ).lipschitzOnWith.absolutelyContinuousOnInterval
  have he : (∫ t, deriv (u ∘ γ) t ∂μ) = u x - u z := by
    simpa [μ,intervalIntegral.integral_of_le zero_le_one,γ] using hac.integral_deriv_eq_sub
  have hi : Integrable (deriv (u ∘ γ)) μ := hac.intervalIntegrable_deriv.1
  have hgm : Measurable g := ((measurable_fderiv ℝ u).comp hγ.continuous.measurable).norm
  have hgi : Integrable g μ := Integrable.of_bound hgm.aestronglyMeasurable K
    (.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g t from norm_nonneg _)]
      exact norm_fderiv_le_of_lipschitz ℝ hu)
  have hle : |u x - u z| ≤ ‖x - z‖ * ∫ t, g t ∂μ := by
    rw [← he,← Real.norm_eq_abs,← integral_const_mul]
    apply (norm_integral_le_integral_norm _).trans
    refine integral_mono_ae hi.norm (hgi.const_mul _) ?_
    filter_upwards [hx] with t ht
    have hder : HasDerivAt γ (x - z) t := by
      simpa [γ] using (((hasDerivAt_id' t).smul_const (x - z)).const_add z)
    have hd := HasFDerivAt.comp_hasDerivAt (f := γ) t ht.hasFDerivAt hder
    rw [hd.deriv,mul_comm]
    exact (fderiv ℝ u (γ t)).le_opNorm (x - z)
  have hp0 := zero_le_one.trans hp
  have hpi : Integrable (fun t => g t ^ p) μ :=
    Integrable.of_bound (hgm.pow_const p).aestronglyMeasurable ((K : ℝ)^p)
      (.of_forall fun t => by
        rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ g t from norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hu) hp0)
  have hj := (convexOn_rpow hp).map_integral_le
    (continuousOn_id.rpow_const (fun _ _ => Or.inr hp0)) isClosed_Ici
    (.of_forall fun t => show g t ∈ Ici 0 from norm_nonneg _) hgi hpi
  apply (Real.rpow_le_rpow (abs_nonneg _) hle hp0).trans
  rw [Real.mul_rpow (norm_nonneg _) (integral_nonneg fun t => show 0 ≤ g t from norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg (norm_nonneg _) _)

end LeanGeometry.QValued
