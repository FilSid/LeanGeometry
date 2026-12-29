module

import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeLocal
import Mathlib.Util.AssertNoSorry

/-! # Weighted restricted chart volume in Euclidean coordinates -/

open KAWA LeanGeometry.Kahler Set MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X]

example (Ω : PositiveVolume n X) (z : OpenPartialHomeomorph X V(n))
    (hz : z ∈ maximalAtlas I(n) ω X) (c : ℝ) (x₀ : X) (S : Set X) (ρ : X → ℝ≥0∞)
    (hS : @MeasurableSet X (borel X) S) (hρ : @Measurable X ℝ≥0∞ (borel X) _ ρ) :
    letI : MeasurableSpace X := borel X
    let a := maximalEuclideanChart z
    let W := a.target.indicator (fun q ↦ maximalVolumeWeight Ω z c q *
      (S.indicator ρ) (maximalChartInverse z x₀ q))
    Measurable W ∧ ((maximalChartVolume Ω z c).withDensity ρ).restrict S =
      ((volume : Measure E(n)).withDensity W).map a.symm :=
  maximalChartVolume_weighted_restrict Ω z hz c x₀ S ρ hS hρ
assert_no_sorry LeanGeometry.Kahler.maximalChartVolume_weighted_restrict
