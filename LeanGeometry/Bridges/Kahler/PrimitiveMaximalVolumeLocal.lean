module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeGlue
public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeInverse

/-! # Measurable coordinate weights on a chart piece -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter Function MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X]

private theorem map_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {p : A → B} (hp : AEMeasurable p μ) {r : B → ℝ≥0∞} (hr : Measurable r) :
    (μ.map p).withDensity r = (μ.withDensity (r ∘ p)).map p := by
  ext1 s hs
  rw [withDensity_apply _ hs, Measure.restrict_map_of_aemeasurable hp hs,
    lintegral_map' hr.aemeasurable hp.restrict,
    Measure.map_apply_of_aemeasurable (hp.mono_ac (withDensity_absolutelyContinuous _ _)) hs,
    withDensity_apply₀ _ (hp.nullMeasurable hs)]
  rfl

/-- Restricting and weighting a chart volume gives a globally measurable
Euclidean density, extended by zero outside the chart target. -/
theorem maximalChartVolume_weighted_restrict (Ω : PositiveVolume n X)
    (z : OpenPartialHomeomorph X V(n)) (hz : z ∈ maximalAtlas I(n) ω X)
    (c : ℝ) (x₀ : X) (S : Set X) (ρ : X → ℝ≥0∞)
    (hS : @MeasurableSet X (borel X) S) (hρ : @Measurable X ℝ≥0∞ (borel X) _ ρ) :
    letI : MeasurableSpace X := borel X
    let a := maximalEuclideanChart z
    let W := a.target.indicator (fun q ↦ maximalVolumeWeight Ω z c q *
      (S.indicator ρ) (maximalChartInverse z x₀ q))
    Measurable W ∧
    ((maximalChartVolume Ω z c).withDensity ρ).restrict S =
      ((volume : Measure E(n)).withDensity W).map a.symm := by
  classical
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let a := maximalEuclideanChart z
  let g := S.indicator ρ
  let j := maximalVolumeWeight Ω z c
  let b := maximalChartInverse z x₀
  let W := a.target.indicator (fun q ↦ j q * g (b q))
  have hg : Measurable g := hρ.indicator hS
  have hb : Measurable b := maximalChartInverse_measurable z x₀
  have hj : Measurable j := maximalVolumeWeight_measurable Ω z hz c
  have hW : Measurable W := (hj.mul (hg.comp hb)).indicator a.open_target.measurableSet
  refine ⟨hW, ?_⟩
  have ha : AEMeasurable a.symm ((volume.restrict a.target).withDensity j) :=
    (ContinuousOn.aemeasurable a.symm.continuousOn a.open_target.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  change ((((volume.restrict a.target).withDensity j).map a.symm).withDensity ρ).restrict S = _
  have hj' : AEMeasurable j (volume.restrict a.target) := hj.aemeasurable
  have hi : AEMeasurable (g ∘ a.symm) (volume.restrict a.target) :=
    hg.comp_aemeasurable (ContinuousOn.aemeasurable a.symm.continuousOn a.open_target.measurableSet)
  rw [restrict_withDensity hS, ← withDensity_indicator hS, map_density ha hg,
    ← withDensity_mul₀ hj' hi]
  apply congrArg (Measure.map a.symm)
  change (volume.restrict a.target).withDensity (j * (g ∘ a.symm)) = volume.withDensity W
  rw [show W = a.target.indicator (fun q ↦ j q * g (b q)) from rfl,
    withDensity_indicator a.open_target.measurableSet]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem a.open_target.measurableSet] with q hq
  change j q * g (a.symm q) = j q * g (b q)
  change j q * g (a.symm q) = j q * g (maximalChartInverse z x₀ q)
  rw [maximalChartInverse_apply z x₀ hq]

end LeanGeometry.Kahler
