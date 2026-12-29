module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeProduct

/-! # A measurable weighted product marginal -/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Set Function
open scoped ENNReal
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

/-- The first marginal of a nonnegative measurable product density is
itself a density, given by integration over the second coordinate. -/
theorem map_withDensity_prod_fst {m r : ℕ} (W : E(m) × E(r) → ℝ≥0∞)
    (hW : Measurable W) :
    Measurable (fun y ↦ ∫⁻ v, W (y,v) ∂volume) ∧
      (((volume : Measure E(m)).prod (volume : Measure E(r))).withDensity W).map Prod.fst =
        (volume : Measure E(m)).withDensity (fun y ↦ ∫⁻ v, W (y,v) ∂volume) := by
  refine ⟨hW.lintegral_prod_right', ?_⟩
  ext1 s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_fst hs),
    lintegral_prod _ ((hW.indicator (measurable_fst hs)).aemeasurable),
    ← lintegral_indicator hs]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ s
  · rw [Set.indicator_of_mem hy]
    apply lintegral_congr
    intro v
    exact Set.indicator_of_mem (show (y,v) ∈ Prod.fst ⁻¹' s from hy) W
  · rw [Set.indicator_of_notMem hy, ← lintegral_zero]
    apply lintegral_congr
    intro v
    exact Set.indicator_of_notMem (show (y,v) ∉ Prod.fst ⁻¹' s from hy) W

private theorem map_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {p : A → B} (hp : AEMeasurable p μ) {r : B → ℝ≥0∞} (hr : Measurable r) :
    (μ.map p).withDensity r = (μ.withDensity (r ∘ p)).map p := by
  ext1 s hs
  rw [withDensity_apply _ hs, Measure.restrict_map_of_aemeasurable hp hs,
    lintegral_map' hr.aemeasurable hp.restrict,
    Measure.map_apply_of_aemeasurable (hp.mono_ac (withDensity_absolutelyContinuous _ _)) hs,
    withDensity_apply₀ _ (hp.nullMeasurable hs)]
  rfl

/-- The product marginal with the specified Haar factor of the splitting. -/
theorem euclideanSplit_weighted_marginal_of_map_volume {n m r : ℕ}
    (P : (Fin n → ℂ) ≃L[ℂ] ((Fin m → ℂ) × (Fin r → ℂ))) {k : ℝ}
    (hmap : (volume : Measure E(n)).map (euclideanSplit P) =
      ENNReal.ofReal k • ((volume : Measure E(m)).prod (volume : Measure E(r)))) :
    ∀ W : E(n) → ℝ≥0∞, Measurable W →
      let L := euclideanSplit P
      Measurable (fun y ↦ ENNReal.ofReal k * ∫⁻ v, W (L.symm (y,v)) ∂volume) ∧
      ((volume : Measure E(n)).withDensity W).map (Prod.fst ∘ L) =
        (volume : Measure E(m)).withDensity
          (fun y ↦ ENNReal.ofReal k * ∫⁻ v, W (L.symm (y,v)) ∂volume) := by
  intro W hW
  let L := euclideanSplit P
  let R := W ∘ L.symm
  have hR : Measurable R := hW.comp L.symm.continuous.measurable
  have hW' : W = R ∘ L := by
    funext x
    exact (congrArg W (L.symm_apply_apply x)).symm
  have hmapW : ((volume : Measure E(n)).withDensity W).map L =
      (ENNReal.ofReal k • ((volume : Measure E(m)).prod (volume : Measure E(r)))).withDensity R := by
    rw [hW', ← map_density L.continuous.measurable.aemeasurable hR, hmap]
  have hm := map_withDensity_prod_fst R hR
  refine ⟨measurable_const.mul hm.1, ?_⟩
  rw [← Measure.map_map measurable_fst L.continuous.measurable, hmapW,
    withDensity_smul_measure, Measure.map_smul _ measurable_fst.aemeasurable, hm.2,
    ← withDensity_smul' _ _ (ENNReal.ofReal_ne_top : ENNReal.ofReal k ≠ ⊤)]
  rfl

/-- The projection of any measurable weight in a fixed splitting has a
measurable base density given by the integral of the vertical slices. -/
theorem euclideanSplit_weighted_marginal {n m r : ℕ}
    (P : (Fin n → ℂ) ≃L[ℂ] ((Fin m → ℂ) × (Fin r → ℂ))) :
    ∃ k : ℝ, 0 < k ∧ ∀ W : E(n) → ℝ≥0∞, Measurable W →
      let L := euclideanSplit P
      Measurable (fun y ↦ ENNReal.ofReal k * ∫⁻ v, W (L.symm (y,v)) ∂volume) ∧
      ((volume : Measure E(n)).withDensity W).map (Prod.fst ∘ L) =
        (volume : Measure E(m)).withDensity
          (fun y ↦ ENNReal.ofReal k * ∫⁻ v, W (L.symm (y,v)) ∂volume) := by
  obtain ⟨k, hk, hmap⟩ := euclideanSplit_map_volume P
  exact ⟨k, hk, euclideanSplit_weighted_marginal_of_map_volume P hmap⟩

end LeanGeometry.Kahler
