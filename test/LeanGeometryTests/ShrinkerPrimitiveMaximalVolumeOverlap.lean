module

import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeOverlap
import Mathlib.Util.AssertNoSorry

/-! # Weighted measure transport on maximal-chart overlaps -/

open KAWA LeanGeometry.Kahler Set MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] {z u : OpenPartialHomeomorph X V(n)}

example (Ω : PositiveVolume n X) (c : ℝ)
    (hz : z ∈ maximalAtlas I(n) ω X) (hu : u ∈ maximalAtlas I(n) ω X) :
    let T := (maximalEuclideanChart z).symm.trans (maximalEuclideanChart u)
    ((volume.restrict T.source).withDensity (maximalVolumeWeight Ω z c)).map T =
      (volume.restrict T.target).withDensity (maximalVolumeWeight Ω u c) :=
  maximalVolumeWeight_transition Ω c hz hu
assert_no_sorry LeanGeometry.Kahler.maximalVolumeWeight_transition
