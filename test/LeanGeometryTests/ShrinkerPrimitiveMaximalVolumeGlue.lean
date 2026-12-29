module

import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeGlue
import Mathlib.Util.AssertNoSorry

/-! # Overlap gluing for maximal-chart volume measures -/

open KAWA LeanGeometry.Kahler Set MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] {z u : OpenPartialHomeomorph X V(n)}

example (Ω : PositiveVolume n X) (c : ℝ) :
    ∃ μ : @Measure X (borel X), μ = maximalChartVolume Ω z c := ⟨_, rfl⟩
assert_no_sorry LeanGeometry.Kahler.maximalChartVolume

example (Ω : PositiveVolume n X) (c : ℝ)
    (hz : z ∈ maximalAtlas I(n) ω X) (hu : u ∈ maximalAtlas I(n) ω X) :
    letI : MeasurableSpace X := borel X
    (maximalChartVolume Ω z c).restrict u.source =
      (maximalChartVolume Ω u c).restrict z.source :=
  maximalChartVolume_overlap Ω c hz hu
assert_no_sorry LeanGeometry.Kahler.maximalChartVolume_overlap
