module

import LeanGeometry.Geometry.Kahler.PrimitiveAtlasVolume
import Mathlib.Util.AssertNoSorry

/-! # Maximal-atlas coefficients of a positive volume -/

open KAWA Set Filter IsManifold
open scoped ContDiff Manifold Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] {z u : OpenPartialHomeomorph X V(n)} {x : X}
  (Ω : PositiveVolume n X)

example (z : OpenPartialHomeomorph X V(n)) (x : X) :
    Ω.atlasDensity z x = Complex.normSq (canonicalTransition z (achart V(n) x).val x) *
      Ω.density (achart V(n) x) ((achart V(n) x).val x) := rfl
assert_no_sorry KAWA.PositiveVolume.atlasDensity

example (hz : z ∈ maximalAtlas I(n) ω X) (hx : x ∈ z.source)
    (e : Chart n X) (he : x ∈ e.val.source) :
    Ω.atlasDensity z x =
      Complex.normSq (canonicalTransition z e.val x) * Ω.density e (e.val x) :=
  Ω.atlasDensity_eq hz hx e he
assert_no_sorry KAWA.PositiveVolume.atlasDensity_eq

example (hz : z ∈ maximalAtlas I(n) ω X) (hu : u ∈ maximalAtlas I(n) ω X)
    (hx : x ∈ z.source) (hx' : x ∈ u.source) :
    Ω.atlasDensity z x =
      Complex.normSq (canonicalTransition z u x) * Ω.atlasDensity u x :=
  Ω.atlasDensity_change hz hu hx hx'
assert_no_sorry KAWA.PositiveVolume.atlasDensity_change

example (hz : z ∈ maximalAtlas I(n) ω X) (hx : x ∈ z.source) :
    0 < Ω.atlasDensity z x := Ω.atlasDensity_pos hz hx
assert_no_sorry KAWA.PositiveVolume.atlasDensity_pos

example {r : ℕ} (hz : z ∈ maximalAtlas I(n) ω X) {ι : V(r) → X} {v : V(r)}
    (hi : ContinuousAt ι v) (hx : ι v ∈ z.source) (e : Chart n X)
    (he : ι v ∈ e.val.source) (ha : ContDiffAt ℂ ω (z ∘ ι) v) :
    ∃ b : V(r) → ℂ, ContDiffAt ℂ ω b v ∧ b v ≠ 0 ∧
      Ω.atlasDensity z ∘ ι =ᶠ[𝓝 v]
        fun t ↦ Complex.normSq (b t) * Ω.density e (e.val (ι t)) :=
  Ω.atlasDensity_germ hz hi hx e he ha
assert_no_sorry KAWA.PositiveVolume.atlasDensity_germ
