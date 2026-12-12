module

public import LeanGeometry.GMT.QValued.DLSApproxDiff
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Source changes at points of approximate differentiability -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Metric Set Topology Asymptotics
open scoped ENNReal NNReal Pointwise
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {S T : Set (Source m)} {x : Source m}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Source m → Sym E Q} {a : Fin Q → E} {L : Fin Q → Source m →L[ℝ] E}

variable {φ ψ : Source m → Source m}

private theorem volume_image_le {K : ℝ≥0} (h : LipschitzOnWith K φ S) :
    volume (φ '' S) ≤ (K : ℝ≥0∞)^m * volume S := by
  let μ : Measure (Source m) := μH[(m : ℝ)]
  have : μ.IsAddHaarMeasure := by
    have hh : Module.finrank ℝ (Source m) = m := by simp [Source]
    simpa only [hh] using
      (inferInstance :
        (μH[(Module.finrank ℝ (Source m) : ℝ)] : Measure (Source m)).IsAddHaarMeasure)
  have hm := h.hausdorffMeasure_image_le (Nat.cast_nonneg m)
  rw [ENNReal.rpow_natCast] at hm
  rw [Measure.isAddLeftInvariant_eq_smul volume μ,Measure.smul_apply,Measure.smul_apply,
    Measure.nnreal_smul_coe_apply,Measure.nnreal_smul_coe_apply,mul_left_comm]
  exact mul_le_mul_right hm _

private theorem measurable_inter_preimage (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hφ : ContinuousOn φ T) : MeasurableSet (T ∩ φ ⁻¹' S) := by
  have h : MeasurableSet ((Subtype.val : T → Source m) ⁻¹' (φ ⁻¹' S)) :=
    (continuousOn_iff_continuous_domRestrict.mp hφ).measurable hs
  simpa only [image_preimage_eq_inter_range,Subtype.range_val,inter_comm] using
    (MeasurableEmbedding.subtype_coe ht).measurableSet_image' h

/-- A local C¹ change of coordinates with a local C¹ left inverse
pulls a set of density one back to a set containing a set of density one. -/
theorem DLSDensityOne.preimage (hs : DLSDensityOne S (φ x))
    (hφ : ContDiffAt ℝ 1 φ x) (hψ : ContDiffAt ℝ 1 ψ (φ x))
    (hi : ∀ᶠ y in 𝓝 x, ψ (φ y) = y) :
    ∃ T, DLSDensityOne T x ∧ MapsTo φ T S := by
  obtain ⟨k,U,hU,hk⟩ := hφ.exists_lipschitzOnWith
  obtain ⟨J,V,hV,hJ⟩ := hψ.exists_lipschitzOnWith
  let K := max k 1
  have hK := hk.weaken (show k ≤ K from le_max_left _ _)
  have hKp : 0 < (K : ℝ) := NNReal.coe_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU
    (inter_mem (hφ.continuousAt.preimage_mem_nhds hV) hi))
  let T := ball x ρ ∩ φ ⁻¹' S
  have ht : MeasurableSet T := measurable_inter_preimage hs.1 measurableSet_ball
    (hK.continuousOn.mono fun _ hy => (hball hy).1)
  refine ⟨T,(dls_density_one_iff ht ⟨mem_ball_self hρ,hs.2.1⟩).mpr ?_,fun _ hy => hy.2⟩
  have hlim : Tendsto (fun r : ℝ => (K : ℝ) * r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds :
        𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul (K : ℝ))
    filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hKp hr
  let C := ENNReal.ofReal ((K : ℝ)^Module.finrank ℝ (Source m))
  have hC : C ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hKp _)).ne'
  have hCt : C ≠ ∞ := ENNReal.ofReal_ne_top
  have hlim' := ENNReal.Tendsto.const_mul (a := (J : ℝ≥0∞)^m * C)
    (((dls_density_one_iff hs.1 hs.2.1).mp hs).comp hlim) (Or.inr (by finiteness))
  rw [mul_zero] at hlim'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [eventually_lt_nhds hρ |>.filter_mono nhdsWithin_le_nhds] with r hr
  let A := Sᶜ ∩ closedBall (φ x) ((K : ℝ)*r)
  have hsub : Tᶜ ∩ closedBall x r ⊆ ψ '' (A ∩ V) := by
    rintro y ⟨hy,hyr⟩
    have hyρ := closedBall_subset_ball hr hyr
    obtain ⟨hyU,hyV,hey⟩ := hball hyρ
    refine ⟨φ y,⟨⟨fun hy' => hy ⟨hyρ,hy'⟩,?_⟩,hyV⟩,hey⟩
    exact (hK.dist_le_mul y hyU x (mem_of_mem_nhds hU)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hyr) hKp.le)
  have hvol : volume (Tᶜ ∩ closedBall x r) ≤ (J : ℝ≥0∞)^m * volume A :=
    (measure_mono hsub).trans ((volume_image_le (hJ.mono inter_subset_right)).trans
      (mul_le_mul_right (measure_mono inter_subset_left) _))
  refine (ENNReal.div_le_div_right hvol _).trans_eq ?_
  change _ = ((J : ℝ≥0∞)^m * C) * (volume A / volume (closedBall (φ x) ((K : ℝ)*r)))
  rw [Measure.addHaar_closedBall_mul_of_pos volume _ hKp,
    Measure.addHaar_closedBall_center volume x,← ENNReal.mul_div_mul_left _ _ hC hCt]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- DLS (1.15) in Proposition 2.8. Local invertibility with C¹ inverse
suffices, so the result applies to diffeomorphisms between open sets. -/
theorem HasApproxQFDerivAt.comp (hf : HasApproxQFDerivAt f a L (φ x))
    (hφ : ContDiffAt ℝ 1 φ x) (hψ : ContDiffAt ℝ 1 ψ (φ x))
    (hi : ∀ᶠ y in 𝓝 x, ψ (φ y) = y) :
    HasApproxQFDerivAt (f ∘ φ) a (fun i => (L i).comp (fderiv ℝ φ x)) x := by
  obtain ⟨U,hU,g,he,hg⟩ := hf
  obtain ⟨V,hV,hm⟩ := hU.preimage hφ hψ hi
  exact ⟨V,hV,g ∘ φ,fun _ hy => he (hm hy),hg.comp (hφ.differentiableAt one_ne_zero).hasFDerivAt⟩

end LeanGeometry.QValued
