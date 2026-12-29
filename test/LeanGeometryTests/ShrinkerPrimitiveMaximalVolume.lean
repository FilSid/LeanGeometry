module

import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolume
import Mathlib.Util.AssertNoSorry

/-! # Real Jacobians of maximal-atlas density changes -/

open KAWA Set IsManifold
open scoped ContDiff Manifold Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] {z u : OpenPartialHomeomorph X V(n)} {x : X}

example (Ω : PositiveVolume n X) (hz : z ∈ maximalAtlas I(n) ω X)
    (hu : u ∈ maximalAtlas I(n) ω X) (hx : x ∈ z.source) (hx' : x ∈ u.source) :
    Ω.atlasDensity z x =
      (fderiv ℝ (u ∘ z.symm) (z x)).det * Ω.atlasDensity u x :=
  Ω.atlasDensity_change_real hz hu hx hx'
assert_no_sorry KAWA.PositiveVolume.atlasDensity_change_real

example (Ω : PositiveVolume n X) (hz : z ∈ maximalAtlas I(n) ω X)
    (hu : u ∈ maximalAtlas I(n) ω X) (hx : x ∈ z.source) (hx' : x ∈ u.source) :
    Ω.atlasDensity z x =
      (fderiv ℝ (fun q ↦ euclideanModelEquiv n
        (u (z.symm ((euclideanModelEquiv n).symm q)))) (euclideanModelEquiv n (z x))).det *
          Ω.atlasDensity u x :=
  Ω.atlasDensity_change_euclidean hz hu hx hx'
assert_no_sorry KAWA.PositiveVolume.atlasDensity_change_euclidean
