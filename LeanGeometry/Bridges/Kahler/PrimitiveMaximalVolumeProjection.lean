module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeLocal
public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeMarginal

/-! # Projection of a weighted maximal-chart measure -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter Function MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n m r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X]

/-- Projection of a weighted chart piece, retaining the specified Haar factor. -/
theorem maximalChartVolume_projection_of_map_volume
    (P : V(n) ≃L[ℂ] (V(m) × V(r))) {k : ℝ}
    (hmap : (volume : Measure E(n)).map (euclideanSplit P) =
      ENNReal.ofReal k • ((volume : Measure E(m)).prod (volume : Measure E(r)))) :
    ∀ (q : X → V(m)),
      @Measurable X V(m) (borel X) _ q →
      ∀ (z : OpenPartialHomeomorph X V(n)), z ∈ maximalAtlas I(n) ω X →
      (∀ x ∈ z.source, (P (z x)).1 = q x) →
      ∀ (Ω : PositiveVolume n X) (c : ℝ) (x₀ : X)
      (S : Set X) (ρ : X → ℝ≥0∞),
      @MeasurableSet X (borel X) S → @Measurable X ℝ≥0∞ (borel X) _ ρ →
      letI : MeasurableSpace X := borel X
      let a := maximalEuclideanChart z
      let L := euclideanSplit P
      let W := a.target.indicator (fun t ↦ maximalVolumeWeight Ω z c t *
        (S.indicator ρ) (maximalChartInverse z x₀ t))
      let H := fun y ↦ ENNReal.ofReal k * ∫⁻ v, W (L.symm (y,v)) ∂volume
      Measurable H ∧
        (((maximalChartVolume Ω z c).withDensity ρ).restrict S).map
            (fun x ↦ euclideanModelEquiv m (q x)) = (volume : Measure E(m)).withDensity H := by
  have hproduct := euclideanSplit_weighted_marginal_of_map_volume P hmap
  intro q hqmeas z hz hq Ω c x₀ S ρ hS hρ
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let a := maximalEuclideanChart z
  let L := euclideanSplit P
  let W := a.target.indicator (fun t ↦ maximalVolumeWeight Ω z c t *
    (S.indicator ρ) (maximalChartInverse z x₀ t))
  let ν := (volume : Measure E(n)).withDensity W
  have hlocal := maximalChartVolume_weighted_restrict Ω z hz c x₀ S ρ hS hρ
  have hm := hproduct W hlocal.1
  refine ⟨hm.1, ?_⟩
  have hsupport : ∀ᵐ t ∂ν, t ∈ a.target := by
    change ∀ᵐ t ∂volume.withDensity (a.target.indicator _), t ∈ a.target
    rw [withDensity_indicator a.open_target.measurableSet]
    exact (ae_restrict_mem a.open_target.measurableSet).filter_mono
      (withDensity_absolutelyContinuous _ _).ae_le
  have ha : AEMeasurable a.symm ν := by
    change AEMeasurable a.symm (volume.withDensity (a.target.indicator _))
    rw [withDensity_indicator a.open_target.measurableSet]
    exact (ContinuousOn.aemeasurable a.symm.continuousOn a.open_target.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hQ : Measurable (fun x ↦ euclideanModelEquiv m (q x)) :=
    (euclideanModelEquiv m).continuous.measurable.comp hqmeas
  rw [hlocal.2, hQ.aemeasurable.map_map_of_aemeasurable ha]
  have he : (fun t ↦ euclideanModelEquiv m (q (a.symm t))) =ᵐ[ν] Prod.fst ∘ L := by
    filter_upwards [hsupport] with t ht
    have hp : a.symm t ∈ z.source := a.map_target ht
    have hr : z (a.symm t) = (euclideanModelEquiv n).symm t := z.right_inv ht
    change euclideanModelEquiv m (q (a.symm t)) = (L t).1
    rw [euclideanSplit_apply, ← hq _ hp, hr]
  change Measure.map (fun t ↦ euclideanModelEquiv m (q (a.symm t))) ν = _
  rw [Measure.map_congr he]
  exact hm.2

/-- A chart piece projects to a measurable product-coordinate marginal.
The Haar factor depends only on the common splitting. -/
theorem exists_maximalChartVolume_projection
    (P : V(n) ≃L[ℂ] (V(m) × V(r))) :
    ∃ k : ℝ, 0 < k ∧ ∀ (q : X → V(m)),
      @Measurable X V(m) (borel X) _ q →
      ∀ (z : OpenPartialHomeomorph X V(n)), z ∈ maximalAtlas I(n) ω X →
      (∀ x ∈ z.source, (P (z x)).1 = q x) →
      ∀ (Ω : PositiveVolume n X) (c : ℝ) (x₀ : X)
      (S : Set X) (ρ : X → ℝ≥0∞),
      @MeasurableSet X (borel X) S → @Measurable X ℝ≥0∞ (borel X) _ ρ →
      letI : MeasurableSpace X := borel X
      let a := maximalEuclideanChart z
      let L := euclideanSplit P
      let W := a.target.indicator (fun t ↦ maximalVolumeWeight Ω z c t *
        (S.indicator ρ) (maximalChartInverse z x₀ t))
      let H := fun y ↦ ENNReal.ofReal k * ∫⁻ v, W (L.symm (y,v)) ∂volume
      Measurable H ∧
        (((maximalChartVolume Ω z c).withDensity ρ).restrict S).map
            (fun x ↦ euclideanModelEquiv m (q x)) = (volume : Measure E(m)).withDensity H := by
  obtain ⟨k, hk, hmap⟩ := euclideanSplit_map_volume P
  exact ⟨k, hk, maximalChartVolume_projection_of_map_volume P hmap⟩

end LeanGeometry.Kahler
