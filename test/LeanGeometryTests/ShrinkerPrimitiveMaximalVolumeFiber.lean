module

import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeFiber
import Mathlib.Util.AssertNoSorry

/-! # Adapted fiber slices in the maximal atlas -/

open KAWA Set IsManifold
open scoped Manifold ContDiff Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n m r : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace V(n) X] [ChartedSpace V(m) Y] [IsManifold I(n) ω X]
  {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(r))}
  [ChartedSpace V(r) {p // f p = y}] [IsManifold I(r) ω {p // f p = y}]
  (A : Chart r {p // f p = y} → OpenPartialHomeomorph X V(n))
  (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
  {z : OpenPartialHomeomorph X V(n)} {u : OpenPartialHomeomorph {p // f p = y} V(r)}

example (h : IsFiberSlice f y P z u) : u ∈ maximalAtlas I(r) ω {p // f p = y} :=
  fiber_slice_mem_maximalAtlas A hA h
assert_no_sorry KAWA.fiber_slice_mem_maximalAtlas

example (Ω : PositiveVolume n X) (h : IsFiberSlice f y P z u)
    {p : {p // f p = y}} (hp : p ∈ u.source) :
    (inducedFiberVolume Ω A hA).atlasDensity u p = Ω.atlasDensity z p.val :=
  inducedFiberVolume_atlasDensity A Ω hA h hp
assert_no_sorry KAWA.inducedFiberVolume_atlasDensity
