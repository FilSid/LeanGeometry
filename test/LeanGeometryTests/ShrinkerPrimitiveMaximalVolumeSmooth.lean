module

import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeSmooth
import Mathlib.Util.AssertNoSorry

/-! # Smoothness of maximal-atlas volume densities -/

open KAWA Set IsManifold
open scoped ContDiff Manifold Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] {z : OpenPartialHomeomorph X V(n)}

example (Ω : PositiveVolume n X) (hz : z ∈ maximalAtlas I(n) ω X)
    {v : V(n)} (hv : v ∈ z.target) :
    ContDiffAt ℝ ∞ (fun t ↦ Ω.atlasDensity z (z.symm t)) v :=
  Ω.atlasDensity_maximal_smooth hz hv
assert_no_sorry KAWA.PositiveVolume.atlasDensity_maximal_smooth
