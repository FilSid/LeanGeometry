module

import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeProjection
import Mathlib.Util.AssertNoSorry

/-! # Projected chart volume has a measurable product-coordinate density -/

open KAWA LeanGeometry.Kahler Set MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n m r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X]

example
    (P : V(n) ≃L[ℂ] (V(m) × V(r))) (q : X → V(m))
    (hqmeas : @Measurable X V(m) (borel X) _ q)
    (z : OpenPartialHomeomorph X V(n)) (hz : z ∈ maximalAtlas I(n) ω X)
    (hq : ∀ x ∈ z.source, (P (z x)).1 = q x) :
    ∃ k : ℝ, 0 < k ∧ ∀ (Ω : PositiveVolume n X) (c : ℝ) (x₀ : X)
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
  exists_maximalChartVolume_projection P q hqmeas z hz hq
assert_no_sorry LeanGeometry.Kahler.exists_maximalChartVolume_projection
