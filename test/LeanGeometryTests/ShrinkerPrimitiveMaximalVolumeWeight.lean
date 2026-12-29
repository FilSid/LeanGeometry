module

import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeWeight
import Mathlib.Util.AssertNoSorry

/-! # Measurable extended density for maximal charts -/

open KAWA LeanGeometry.Kahler Set MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] (Ω : PositiveVolume n X)
  (z : OpenPartialHomeomorph X V(n)) (c : ℝ)

example : ∃ w : E(n) → ℝ≥0∞, w = maximalVolumeWeight Ω z c := ⟨_, rfl⟩
assert_no_sorry LeanGeometry.Kahler.maximalVolumeWeight

example (hz : z ∈ maximalAtlas I(n) ω X) : Measurable (maximalVolumeWeight Ω z c) :=
  maximalVolumeWeight_measurable Ω z hz c
assert_no_sorry LeanGeometry.Kahler.maximalVolumeWeight_measurable

example {q : E(n)} (hq : q ∈ (maximalEuclideanChart z).target) :
    maximalVolumeWeight Ω z c q = ENNReal.ofReal (c * Ω.atlasDensity z ((maximalEuclideanChart z).symm q)) :=
  maximalVolumeWeight_apply Ω z c hq
assert_no_sorry LeanGeometry.Kahler.maximalVolumeWeight_apply
