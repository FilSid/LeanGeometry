module

public import LeanGeometry.Ilmanen1995.IntegralSurfaceVarifold
public import LeanGeometry.Ilmanen1995.ParabolicMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Dilation of Hausdorff area, rectifiable carriers and approximate tangents -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

open scoped Pointwise

variable {a : ℝ}

private theorem area_image_smul (ha : 0 < a) (A : Set E) :
    (μHE[2] : Measure E) ((fun x ↦ a • x) '' A) =
      ENNReal.ofReal (a^2) * (μHE[2] : Measure E) A := by
  rw [Measure.euclideanHausdorffMeasure_def,smul_apply,
    smul_apply,Set.image_smul,
    Measure.hausdorffMeasure_smul₀ (by positivity) ha.ne',NNReal.rpow_natCast,
    smul_comm]
  simp [ENNReal.ofReal_pow ha.le,Real.nnNorm_of_nonneg ha.le,ENNReal.smul_def]
  rw [← ENNReal.ofReal_coe_nnreal]
  rfl

/-- Normalized Hausdorff area on a dilated carrier is exactly the
two-dimensional dilation of the original unweighted area. -/
public theorem dilateAreaMeasure_restrict_area (ha : 0 < a) {A : Set E}
    (hA : MeasurableSet A) :
    dilateAreaMeasure a ((μHE[2] : Measure E).restrict A) =
      (μHE[2] : Measure E).restrict ((fun x ↦ a • x) '' A) := by
  let e : E ≃ₜ E := Homeomorph.smulOfNeZero a ha.ne'
  ext U hU
  change (ENNReal.ofReal (a^2) • Measure.map e ((μHE[2] : Measure E).restrict A)) U =
    ((μHE[2] : Measure E).restrict (e '' A)) U
  rw [smul_apply,smul_eq_mul,Measure.map_apply e.measurable hU,
    Measure.restrict_apply' hA,Measure.restrict_apply hU,← area_image_smul ha]
  change μHE[2] (e '' (e ⁻¹' U ∩ A)) = _
  rw [image_preimage_inter]

/-- Dilation carries countable Lipschitz coverings to countable Lipschitz coverings. -/
public theorem IsCountablySurfaceRectifiable.image_smul {A : Set E}
    (h : IsCountablySurfaceRectifiable A) (ha : 0 < a) :
    IsCountablySurfaceRectifiable ((fun x ↦ a • x) '' A) := by
  obtain ⟨ι,hι,D,f,K,hf,hA⟩ := h
  let e (x : E) := a • x
  refine ⟨ι,hι,D,(fun i ↦ e ∘ f i),(fun i ↦ ‖a‖₊ * K i),
    (fun i ↦ (lipschitzWith_smul a).comp_lipschitzOnWith (hf i)),?_⟩
  have hsub : (e '' A \ ⋃ i, (e ∘ f i) '' D i) ⊆ e '' (A \ ⋃ i, f i '' D i) := by
    rintro _ ⟨⟨x,hx,rfl⟩,hn⟩
    refine ⟨x,⟨hx,fun h ↦ hn ?_⟩,rfl⟩
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,y,hy,rfl⟩
  apply measure_mono_null hsub
  rw [area_image_smul ha,hA,mul_zero]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem mem_ball_smul_iff (ha : 0 < a) (x z : E) (r : ℝ) :
    a • z ∈ Metric.ball (a • x) r ↔ z ∈ Metric.ball x (r/a) := by
  rw [Metric.mem_ball,Metric.mem_ball,dist_eq_norm,dist_eq_norm,← smul_sub,
    norm_smul,Real.norm_of_nonneg ha.le,lt_div_iff₀ ha,mul_comm]

variable [FiniteDimensional ℝ E]

/-- Both normalized ball bounds and relative cone excess are unchanged
after rescaling the radius by the same positive factor as the carrier. -/
public theorem HasApproximateSurfaceTangent.dilateAreaMeasure
    {ν : Measure E} {x : E} {P : SurfacePlane E} (h : HasApproximateSurfaceTangent ν x P)
    (ha : 0 < a) : HasApproximateSurfaceTangent (dilateAreaMeasure a ν) (a • x) P := by
  have ht : Tendsto (fun r : ℝ ↦ r/a) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id (x := (0:ℝ)))).div_const a
    filter_upwards [self_mem_nhdsWithin] with r hr using div_pos hr ha
  let e (z : E) := a • z
  have hm : MeasurableEmbedding e := (Homeomorph.smulOfNeZero a ha.ne').measurableEmbedding
  have hm' (U : Set E) : LeanGeometry.Ilmanen1995.dilateAreaMeasure a ν U =
      ENNReal.ofReal (a^2) * ν (e ⁻¹' U) := by
    change (ENNReal.ofReal (a^2) • ν.map e) U = _
    rw [smul_apply,smul_eq_mul,hm.map_apply]
  have hπ (r : ℝ) : Real.pi * r^2 = a^2 * (Real.pi * (r/a)^2) := by
    field_simp
  constructor
  · obtain ⟨c,C,hc,hb⟩ := h.1
    refine ⟨c,C,hc,?_⟩
    filter_upwards [ht.eventually hb] with r hr
    rw [hm',show e ⁻¹' Metric.ball (a • x) r = Metric.ball x (r/a) from
      Set.ext fun z ↦ mem_ball_smul_iff ha x z r,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg _),hπ r,mul_div_mul_left _ _ (pow_ne_zero 2 ha.ne')]
    exact hr
  · intro ε hε
    apply ((h.2 ε hε).comp ht).congr'
    refine Eventually.of_forall fun r ↦ ?_
    have he : e ⁻¹' {z ∈ Metric.ball (a • x) r |
        ε * ‖z - a • x‖ < ‖surfaceVarifoldNormalPosition (z-a • x,P)‖} =
        {z ∈ Metric.ball x (r/a) |
        ε * ‖z-x‖ < ‖surfaceVarifoldNormalPosition (z-x,P)‖} := by
      ext z
      simp only [mem_preimage,mem_ofPred_eq,e,mem_ball_smul_iff ha,
        surfaceVarifoldNormalPosition,← smul_sub,map_smul,norm_smul,Real.norm_of_nonneg ha.le]
      rw [mul_left_comm ε a,mul_lt_mul_iff_right₀ ha]
    dsimp only [comp_apply]
    rw [hm',he,hπ r,ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
        ENNReal.ofReal_ne_top]

end LeanGeometry.Ilmanen1995
