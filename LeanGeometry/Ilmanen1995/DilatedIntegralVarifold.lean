module

public import LeanGeometry.Ilmanen1995.DilatedApproximateTangent
public import LeanGeometry.Ilmanen1995.WeakDilationBrakke
import LeanGeometry.Ilmanen1995.StaticShrinkerSpatialTangents

/-! # Transport of an integral surface varifold along the negative-time dilations -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

private theorem comap_dilate_area {a : ℝ} (ha : 0 < a) {A : Set E}
    (hA : MeasurableSet A) (ν : Measure E) :
    let e : E ≃ₜ E := Homeomorph.smulOfNeZero a ha.ne'
    let B := e '' A
    (dilateAreaMeasure a ν).comap ((↑) : B → E) =
      ENNReal.ofReal (a^2) • ((ν.comap ((↑) : A → E)).map (e.image A)) := by
  intro e B
  have hB : MeasurableSet B := e.measurableEmbedding.measurableSet_image' hA
  ext V hV
  have he : e ⁻¹' (((↑) : B → E) '' V) =
      ((↑) : A → E) '' ((e.image A) ⁻¹' V) := by
    ext x
    constructor
    · rintro ⟨b,hb,hbx⟩
      obtain ⟨z,hz,hzb⟩ := b.property
      have hz' : z = x := e.injective (hzb.trans hbx)
      subst x
      refine ⟨⟨z,hz⟩,?_,rfl⟩
      change e.image A ⟨z,hz⟩ ∈ V
      rwa [show e.image A ⟨z,hz⟩ = b from Subtype.ext hzb]
    · rintro ⟨x,hx,rfl⟩
      exact ⟨e.image A x,hx,rfl⟩
  rw [(MeasurableEmbedding.subtype_coe hB).comap_apply,smul_apply,
    (e.image A).measurableEmbedding.map_apply,(MeasurableEmbedding.subtype_coe hA).comap_apply]
  change (ENNReal.ofReal (a^2) • ν.map e) _ = _
  rw [smul_apply,e.measurableEmbedding.map_apply,he]

private theorem dilate_area_withDensity {a : ℝ} (ha : 0 < a) (ν : Measure E)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    let e : E ≃ₜ E := Homeomorph.smulOfNeZero a ha.ne'
    (dilateAreaMeasure a ν).withDensity (f ∘ e.symm) = dilateAreaMeasure a (ν.withDensity f) := by
  intro e
  change (ENNReal.ofReal (a^2) • ν.map e).withDensity (f ∘ e.symm) =
    ENNReal.ofReal (a^2) • (ν.withDensity f).map e
  rw [withDensity_smul_measure]
  congr 1
  ext U hU
  rw [Measure.map_apply e.measurable hU,withDensity_apply _ hU,
    setLIntegral_map hU (hf.comp e.symm.measurable) e.measurable,
    withDensity_apply _ (e.measurable hU)]
  simp only [comp_apply,e.symm_apply_apply]

variable [FiniteDimensional ℝ E]

/-- Every negative-time dilation of an integral surface varifold is integral.
The transported carrier has unweighted Hausdorff area, and the multiplicity
and tangent are the pullbacks from the original carrier. -/
public theorem IsIntegralSurfaceVarifold.weakShrinkerDilatedVarifold
    {W : Measure (SurfaceVarifoldPoint E)} (h : IsIntegralSurfaceVarifold W)
    {t : ℝ} (ht : t < 0) : IsIntegralSurfaceVarifold (weakShrinkerDilatedVarifold W t) := by
  obtain ⟨hW,A,n,τ,hA,hrect,hn,hτ,hfin,hae,heq⟩ := h
  let a := Real.sqrt (-t)
  have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  let e : E ≃ₜ E := Homeomorph.smulOfNeZero a ha.ne'
  let B := e '' A
  let u : A ≃ₜ B := e.image A
  let σ := τ ∘ u.symm
  let ν := (μHE[2] : Measure E).restrict A
  let ρ := (μHE[2] : Measure E).restrict B
  have hB : MeasurableSet B := e.measurableEmbedding.measurableSet_image' hA
  have hσ : Measurable σ := hτ.comp u.symm.measurable
  have hd : ρ = dilateAreaMeasure a ν := (dilateAreaMeasure_restrict_area ha hA).symm
  refine ⟨regular_parabolicSurfaceVarifoldRescale 0 (inv_pos.mpr ha) W,B,n ∘ e.symm,σ,
    hB,hrect.image_smul ha,hn.comp e.symm.measurable,hσ,?_,?_,?_⟩
  · change IsFiniteMeasureOnCompacts ρ
    rw [hd]
    let : IsFiniteMeasureOnCompacts ν := hfin
    let : IsFiniteMeasureOnCompacts (ν.map e) := Measure.IsFiniteMeasureOnCompacts.map ν e
    exact IsFiniteMeasureOnCompacts.smul (ν.map e) ENNReal.ofReal_ne_top
  · change ∀ᵐ y : B ∂ρ.comap ((↑) : B → E),
      0 < n (e.symm y.val) ∧ HasApproximateSurfaceTangent ρ y.val (σ y)
    rw [hd,comap_dilate_area ha hA]
    refine Eventually.filter_mono (Measure.ae_smul_measure_le _) (u.measurableEmbedding.ae_map_iff.mpr ?_)
    filter_upwards [hae] with x hx
    change 0 < n (e.symm (e x.val)) ∧
      HasApproximateSurfaceTangent (dilateAreaMeasure a ν) (a • x.val) (τ (u.symm (u x)))
    rw [e.symm_apply_apply,u.symm_apply_apply]
    exact ⟨hx.1,hx.2.dilateAreaMeasure ha⟩
  · let f (y : E) : ℝ≥0∞ := n y
    let G (q : SurfaceVarifoldPoint E) := (a • q.1,q.2)
    have hG : Measurable G := (measurable_const.smul measurable_fst).prodMk measurable_snd
    have hh : LeanGeometry.Ilmanen1995.weakShrinkerDilatedVarifold W t =
        ENNReal.ofReal (a^2) • W.map G := by
      simp only [LeanGeometry.Ilmanen1995.weakShrinkerDilatedVarifold,
        parabolicSurfaceVarifoldRescale,inv_inv,sub_zero,G,a]
    have h1 : Measurable (fun x : A ↦ (x.val,τ x)) := measurable_subtype_coe.prodMk hτ
    have h2 : Measurable (fun y : B ↦ (y.val,σ y)) := measurable_subtype_coe.prodMk hσ
    change _ = ((ρ.withDensity (f ∘ e.symm)).comap ((↑) : B → E)).map (fun y ↦ (y.val,σ y))
    rw [hh,hd,dilate_area_withDensity ha ν hn,comap_dilate_area ha hA,heq,
      Measure.map_smul _ h2.aemeasurable,Measure.map_map h2 u.measurable,Measure.map_map hG h1]
    have hc : (fun y : B ↦ (y.val,σ y)) ∘ u = G ∘ (fun x : A ↦ (x.val,τ x)) := by
      funext x
      simp only [comp_apply,σ,u.symm_apply_apply]
      rfl
    rw [hc]

end LeanGeometry.Ilmanen1995
