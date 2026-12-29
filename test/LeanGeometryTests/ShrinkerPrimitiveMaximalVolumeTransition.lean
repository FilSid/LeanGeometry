module

import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeTransition
import Mathlib.Util.AssertNoSorry

/-! # Euclidean transitions for maximal holomorphic charts -/

open KAWA LeanGeometry.Kahler Set IsManifold
open scoped Manifold ContDiff Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] {z u : OpenPartialHomeomorph X V(n)}

example : ∃ a : OpenPartialHomeomorph X E(n), a = maximalEuclideanChart z := ⟨_, rfl⟩
assert_no_sorry LeanGeometry.Kahler.maximalEuclideanChart

example (Ω : PositiveVolume n X) (hz : z ∈ maximalAtlas I(n) ω X)
    (hu : u ∈ maximalAtlas I(n) ω X) {q : E(n)}
    (hq : q ∈ ((maximalEuclideanChart z).symm.trans (maximalEuclideanChart u)).source) :
    let a := maximalEuclideanChart z
    let b := maximalEuclideanChart u
    let F := b ∘ a.symm
    DifferentiableAt ℝ F q ∧
      Ω.atlasDensity z (a.symm q) =
        (fderiv ℝ F q).det * Ω.atlasDensity u (a.symm q) :=
  maximalEuclideanChart_transition Ω hz hu hq
assert_no_sorry LeanGeometry.Kahler.maximalEuclideanChart_transition
