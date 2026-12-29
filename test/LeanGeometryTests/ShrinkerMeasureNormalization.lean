module

import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeGlobal
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Filter Function MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n m r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X]

section
variable [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms n X)}

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (p : X) :
    letI : MeasurableSpace X := borel X
    let a := euclideanChart (achart V(n) p)
    (hw.measureOfVolume Ω).restrict a.source =
      ((MeasureTheory.volume.restrict a.target).withDensity (fun y ↦ ENNReal.ofReal
        (2 ^ n * Ω.density (achart V(n) p) ((euclideanModelEquiv n).symm y)))).map a.symm :=
  hw.measureOfVolume_chart Ω p

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.measureOfVolume_chart

example
    (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (z : OpenPartialHomeomorph X V(n)) (hz : z ∈ maximalAtlas I(n) ω X) :
    letI : MeasurableSpace X := borel X
    (hw.measureOfVolume Ω).restrict z.source = maximalChartVolume Ω z (2 ^ n) :=
  hw.measureOfVolume_maximalChart Ω z hz

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.measureOfVolume_maximalChart

example
    (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (z : OpenPartialHomeomorph X V(n)) (hz : z ∈ maximalAtlas I(n) ω X) :
    letI : MeasurableSpace X := borel X
    let a := maximalEuclideanChart z
    (hw.measureOfVolume Ω).restrict z.source =
      ((MeasureTheory.volume.restrict a.target).withDensity (fun q ↦ ENNReal.ofReal
        (2 ^ n * Ω.atlasDensity z (a.symm q)))).map a.symm :=
  hw.measureOfVolume_maximalChart_density Ω z hz

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.measureOfVolume_maximalChart_density
end

example {n m r : ℕ}
    (P : (Fin n → ℂ) ≃L[ℂ] ((Fin m → ℂ) × (Fin r → ℂ))) {k : ℝ}
    (hmap : (volume : Measure E(n)).map (euclideanSplit P) =
      ENNReal.ofReal k • ((volume : Measure E(m)).prod (volume : Measure E(r)))) :
    ∀ W : E(n) → ℝ≥0∞, Measurable W →
      let L := euclideanSplit P
      Measurable (fun y ↦ ENNReal.ofReal k * ∫⁻ v, W (L.symm (y,v)) ∂volume) ∧
      ((volume : Measure E(n)).withDensity W).map (Prod.fst ∘ L) =
        (volume : Measure E(m)).withDensity
          (fun y ↦ ENNReal.ofReal k * ∫⁻ v, W (L.symm (y,v)) ∂volume) :=
  euclideanSplit_weighted_marginal_of_map_volume P hmap

assert_no_sorry LeanGeometry.Kahler.euclideanSplit_weighted_marginal_of_map_volume

example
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
            (fun x ↦ euclideanModelEquiv m (q x)) = (volume : Measure E(m)).withDensity H :=
  maximalChartVolume_projection_of_map_volume P hmap

assert_no_sorry LeanGeometry.Kahler.maximalChartVolume_projection_of_map_volume

example {n m r : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace V(n) X] [IsManifold I(n) ω X]
    [T2Space X] [SigmaCompactSpace X]
    (P : V(n) ≃L[ℂ] (V(m) × V(r))) (q : X → V(m))
    (hqmeas : @Measurable X V(m) (borel X) _ q)
    [∀ y : E(m), ChartedSpace V(r) {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), IsManifold I(r) ω {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), T2Space {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), SigmaCompactSpace {x // q x = (euclideanModelEquiv m).symm y}]
    (A : ∀ y : E(m), Chart r {x // q x = (euclideanModelEquiv m).symm y} →
      OpenPartialHomeomorph X V(n))
    (hA : ∀ y e, IsFiberSlice q ((euclideanModelEquiv m).symm y) P (A y e) e.val)
    (w : ↥(closedForms n X)) (hw : IsPositiveForm w)
    (wf : ∀ y : E(m), ↥(closedForms r {x // q x = (euclideanModelEquiv m).symm y}))
    (hwf : ∀ y, IsPositiveForm (wf y))
    {k : ℝ} (hk : 0 < k)
    (hmap : (volume : Measure E(n)).map (euclideanSplit P) =
      ENNReal.ofReal k • ((volume : Measure E(m)).prod (volume : Measure E(r)))) :
    ∀ (z : OpenPartialHomeomorph X V(n)),
      z ∈ maximalAtlas I(n) ω X → (∀ x ∈ z.source, (P (z x)).1 = q x) →
      ∀ (_x₀ : X) (Ω : PositiveVolume n X) (S : Set X) (ρ : X → ℝ≥0∞),
      @MeasurableSet X (borel X) S → S ⊆ z.source → @Measurable X ℝ≥0∞ (borel X) _ ρ →
      letI : MeasurableSpace X := borel X
      let μf := fun y : E(m) ↦ (hwf y).measureOfVolume (inducedFiberVolume Ω (A y) (hA y))
      let D := fun y : E(m) ↦ ENNReal.ofReal (k * 2 ^ n / 2 ^ r) *
        ∫⁻ x, (S.indicator ρ) x.val ∂μf y
      AEMeasurable D (volume : Measure E(m)) ∧
        (((hw.measureOfVolume Ω).withDensity ρ).restrict S).map
          (fun x ↦ euclideanModelEquiv m (q x)) = (volume : Measure E(m)).withDensity D :=
  local_fiber_disintegration_of_map_volume P q hqmeas A hA w hw wf hwf hk hmap

assert_no_sorry LeanGeometry.Kahler.local_fiber_disintegration_of_map_volume

example {n m r : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace V(n) X] [IsManifold I(n) ω X]
    [T2Space X] [SigmaCompactSpace X] [Nonempty X]
    (P : V(n) ≃L[ℂ] (V(m) × V(r))) (q : X → V(m))
    (hqmeas : @Measurable X V(m) (borel X) _ q)
    [∀ y : E(m), ChartedSpace V(r) {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), IsManifold I(r) ω {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), T2Space {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), SigmaCompactSpace {x // q x = (euclideanModelEquiv m).symm y}]
    (A : ∀ y : E(m), Chart r {x // q x = (euclideanModelEquiv m).symm y} →
      OpenPartialHomeomorph X V(n))
    (hA : ∀ y e, IsFiberSlice q ((euclideanModelEquiv m).symm y) P (A y e) e.val)
    (w : ↥(closedForms n X)) (hw : IsPositiveForm w)
    (wf : ∀ y : E(m), ↥(closedForms r {x // q x = (euclideanModelEquiv m).symm y}))
    (hwf : ∀ y, IsPositiveForm (wf y))
    (z : X → OpenPartialHomeomorph X V(n))
    (hz : ∀ x, x ∈ (z x).source ∧ z x ∈ maximalAtlas I(n) ω X ∧
      ∀ p ∈ (z x).source, (P (z x p)).1 = q p)
    {k : ℝ} (hk : 0 < k)
    (hmap : (volume : Measure E(n)).map (euclideanSplit P) =
      ENNReal.ofReal k • ((volume : Measure E(m)).prod (volume : Measure E(r)))) :
    ∀ (Ω : PositiveVolume n X) (ρ : X → ℝ≥0∞),
      @Measurable X ℝ≥0∞ (borel X) _ ρ →
      letI : MeasurableSpace X := borel X
      let μf := fun y : E(m) ↦ (hwf y).measureOfVolume (inducedFiberVolume Ω (A y) (hA y))
      let D := fun y : E(m) ↦ ENNReal.ofReal (k * 2 ^ n / 2 ^ r) * ∫⁻ x, ρ x.val ∂μf y
      AEMeasurable D (volume : Measure E(m)) ∧
        ((hw.measureOfVolume Ω).withDensity ρ).map
          (fun x ↦ euclideanModelEquiv m (q x)) = (volume : Measure E(m)).withDensity D :=
  fiber_disintegration_of_map_volume P q hqmeas A hA w hw wf hwf z hz hk hmap

assert_no_sorry LeanGeometry.Kahler.fiber_disintegration_of_map_volume
