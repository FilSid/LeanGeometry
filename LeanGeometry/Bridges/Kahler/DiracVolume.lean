module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeFormula
public import LeanGeometry.Geometry.Kahler.DiracBochnerOperators
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Measure.WithDensity

/-! # Weighted volume in the complex chart model

The positive volume measure in a holomorphic chart has the given positive
density with respect to Haar measure in the model `Fin n → ℂ`. One
normalization constant works for all charts. For the measure weighted by
the potential, the local density is the exponential of the chart log weight.
-/

public section

noncomputable section

namespace LeanGeometry.Kahler

open KAWA Filter IsManifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
  {w : ↥(closedForms n X)}

local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- A single chart-independent constant relates the positive volume to Haar
measure in the original complex chart model. -/
theorem IsPositiveForm.exists_measureOfVolume_chart_model (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) (μ : Measure V) [μ.IsAddHaarMeasure] :
    letI : MeasurableSpace X := borel X
    ∃ c > (0 : ℝ), ∀ e : Chart n X,
      (hw.measureOfVolume Ω).restrict e.val.source =
        ((μ.restrict e.val.target).withDensity
          (fun z ↦ ENNReal.ofReal (c * Ω.density e z))).map e.val.symm := by
  obtain ⟨c₀, hc₀, h₀⟩ := exists_measureOfVolume_maximalChart_density n
  let σ : E ≃ᵐ V := (euclideanModelEquiv n).symm.toHomeomorph.toMeasurableEquiv
  let ν : Measure V := (MeasureTheory.volume : Measure E).map σ
  let : ν.IsAddHaarMeasure := (euclideanModelEquiv n).symm.isAddHaarMeasure_map MeasureTheory.volume
  let k := ν.addHaarScalarFactor μ
  have hk : 0 < (k : ℝ) := by
    exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν μ
  refine ⟨(k : ℝ) * c₀, mul_pos hk hc₀, fun e ↦ ?_⟩
  let a := maximalEuclideanChart e.val
  let ρ (z : E) : ℝ≥0∞ := ENNReal.ofReal (c₀ * Ω.atlasDensity e.val (a.symm z))
  let η := (MeasureTheory.volume.restrict a.target).withDensity ρ
  have ht : σ ⁻¹' e.val.target = a.target := rfl
  have hmap : η.map σ =
      (ν.restrict e.val.target).withDensity (fun z ↦ ENNReal.ofReal (c₀ * Ω.density e z)) := by
    rw [show η = (MeasureTheory.volume.restrict a.target).withDensity ρ from rfl,
      σ.map_withDensity, ← ht, ← σ.measurableEmbedding.restrict_map]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem e.val.open_target.measurableSet (μ := ν)] with z hz
    have hs : e.val.symm z ∈ e.val.source := e.val.map_target hz
    have he : a.symm (σ.symm z) = e.val.symm z := by
      change e.val.symm (σ (σ.symm z)) = e.val.symm z
      rw [σ.apply_symm_apply]
    change ENNReal.ofReal (c₀ * Ω.atlasDensity e.val (a.symm (σ.symm z))) = _
    rw [he, Ω.atlasDensity_eq (subset_maximalAtlas e.property) hs e hs,
      canonicalTransition_self hs, map_one, one_mul, e.val.right_inv hz]
  have hsMeas : AEMeasurable e.val.symm (η.map σ) := by
    rw [hmap]
    exact (e.val.continuousOn_symm.aemeasurable e.val.open_target.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  calc
    _ = η.map a.symm := h₀ hw Ω e.val (subset_maximalAtlas e.property)
    _ = (η.map σ).map e.val.symm :=
      (hsMeas.map_map_of_aemeasurable σ.measurable.aemeasurable).symm
    _ = _ := by
      rw [hmap, show ν = k • μ from Measure.isAddLeftInvariant_eq_smul _ _,
        ← Measure.coe_nnreal_smul, Measure.restrict_smul, withDensity_smul_measure,
        ← withDensity_smul' _ _ (ENNReal.coe_ne_top : (k : ℝ≥0∞) ≠ ⊤)]
      congr 2
      funext z
      rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hk.le,
        mul_assoc]

omit [IsManifold 𝓘(ℂ, V) ω X] [T2Space X] [SigmaCompactSpace X] in
private theorem chart_preimage_inter_source_measurable (e : Chart n X)
    {K : Set V} (hK : MeasurableSet K) : MeasurableSet (e.val ⁻¹' K ∩ e.val.source) := by
  classical
  let g : X → V := e.val.source.piecewise e.val (fun _ ↦ 0)
  have hg : Measurable g :=
    e.val.continuousOn.measurable_piecewise continuousOn_const e.val.open_source.measurableSet
  have h : g ⁻¹' K ∩ e.val.source = e.val ⁻¹' K ∩ e.val.source := by
    ext x
    by_cases hx : x ∈ e.val.source <;> simp [g, hx]
  rw [← h]
  exact (hg hK).inter e.val.open_source.measurableSet

/-- A measurable subset of a chart target pulls the weighted measure back to
Haar measure with density a chart-independent multiple of the exponential
of the chart log weight. -/
theorem IsPositiveForm.exists_weightedVolume_chart_model (hw : IsPositiveForm w)
    (f : FunR) (μ : Measure V) [μ.IsAddHaarMeasure] :
    letI : MeasurableSpace X := borel X
    ∃ c > (0 : ℝ), ∀ (e : Chart n X) {K : Set V}, MeasurableSet K → K ⊆ e.val.target →
      (hw.weightedVolume f).restrict (e.val ⁻¹' K ∩ e.val.source) =
        ((μ.restrict K).withDensity
          (fun z ↦ ENNReal.ofReal (c * Real.exp (chartLogWeight w f e z)))).map e.val.symm := by
  let Ω := scaleVolume hw.volume (-f)
  have hΩ : hw.measureOfVolume Ω = hw.weightedVolume f := by
    dsimp only [Ω]
    rw [hw.measureOfVolume_scaleVolume, hw.measureOfVolume_volume]
    rfl
  obtain ⟨c, hc, hchart⟩ := hw.exists_measureOfVolume_chart_model Ω μ
  refine ⟨c, hc, fun e K hK hKt ↦ ?_⟩
  let S := e.val ⁻¹' K ∩ e.val.source
  let ρ (z : V) : ℝ≥0∞ := ENNReal.ofReal (c * Ω.density e z)
  have hpre : e.val.symm ⁻¹' S ∩ e.val.target = K := by
    ext z
    constructor
    · rintro ⟨hz, hzt⟩
      have h : e.val (e.val.symm z) ∈ K := hz.1
      rwa [e.val.right_inv hzt] at h
    · intro hz
      have hzt := hKt hz
      exact ⟨⟨by simpa only [mem_preimage, e.val.right_inv hzt] using hz,
        e.val.map_target hzt⟩, hzt⟩
  have hsMeas : MeasurableSet S := chart_preimage_inter_source_measurable e hK
  have hsymm : AEMeasurable e.val.symm ((μ.restrict e.val.target).withDensity ρ) :=
    (e.val.continuousOn_symm.aemeasurable e.val.open_target.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [← hΩ, ← Measure.restrict_restrict_of_subset (show S ⊆ e.val.source from inter_subset_right),
    hchart e]
  change (((μ.restrict e.val.target).withDensity ρ).map e.val.symm).restrict S = _
  rw [Measure.restrict_map_of_aemeasurable hsymm hsMeas, restrict_withDensity',
    Measure.restrict_restrict' e.val.open_target.measurableSet, hpre]
  apply congrArg (Measure.map e.val.symm)
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hK (μ := μ)] with z hz
  change ENNReal.ofReal (c * (Real.exp (-f (e.val.symm z)) * hw.volume.density e z)) = _
  rw [hw.volume_apply e (hKt hz), chartLogWeight, sub_eq_add_neg, Real.exp_add,
    Real.exp_log (hw.det_pos e (hKt hz)), mul_comm _ (metricMatrix w e z).det.re]

/-- The weighted integral in a holomorphic chart is the Haar integral of
the integrand times the chart density, up to a constant common to all charts.
The integrability equivalence uses the same chart density. -/
theorem IsPositiveForm.exists_setIntegral_weightedVolume_chart_model (hw : IsPositiveForm w)
    (f : FunR) (μ : Measure V) [μ.IsAddHaarMeasure] :
    letI : MeasurableSpace X := borel X
    ∃ c > (0 : ℝ), ∀ (e : Chart n X) {K : Set V}, MeasurableSet K → K ⊆ e.val.target →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : X → F}, StronglyMeasurable g →
        (∫ x in e.val ⁻¹' K ∩ e.val.source, g x ∂(hw.weightedVolume f)) =
          c • (∫ z in K, Real.exp (chartLogWeight w f e z) • g (e.val.symm z) ∂μ) ∧
        (IntegrableOn g (e.val ⁻¹' K ∩ e.val.source) (hw.weightedVolume f) ↔
          IntegrableOn (fun z ↦ Real.exp (chartLogWeight w f e z) • g (e.val.symm z)) K μ) := by
  obtain ⟨c, hc, hchart⟩ := hw.exists_weightedVolume_chart_model f μ
  refine ⟨c, hc, fun e K hK hKt F _ _ g hg ↦ ?_⟩
  let ρ (z : V) : ℝ≥0∞ := ENNReal.ofReal (c * Real.exp (chartLogWeight w f e z))
  have hρ : AEMeasurable ρ (μ.restrict K) := by
    have h : ContinuousOn (chartLogWeight w f e) K :=
      fun z hz ↦ (hw.chartLogWeight_smooth f e (hKt hz)).continuousAt.continuousWithinAt
    exact ((continuousOn_const.mul h.rexp).aemeasurable hK).ennreal_ofReal
  have hρfinite : ∀ᵐ z ∂μ.restrict K, ρ z < (∞ : ℝ≥0∞) :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hsymm : AEMeasurable e.val.symm ((μ.restrict K).withDensity ρ) :=
    ((e.val.continuousOn_symm.mono hKt).aemeasurable hK).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hρapply (z : V) : (ρ z).toReal • g (e.val.symm z) =
      c • (Real.exp (chartLogWeight w f e z) • g (e.val.symm z)) := by
    dsimp only [ρ]
    rw [ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.exp_pos _).le), mul_smul]
  constructor
  · rw [hchart e hK hKt, integral_map hsymm hg.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hρ hρfinite]
    simp only [hρapply, integral_smul]
  · rw [IntegrableOn, hchart e hK hKt, integrable_map_measure hg.aestronglyMeasurable hsymm,
      integrable_withDensity_iff_integrable_smul₀' hρ hρfinite]
    simp only [Function.comp_apply, hρapply, integrable_fun_smul_iff hc.ne', IntegrableOn]

end LeanGeometry.Kahler
