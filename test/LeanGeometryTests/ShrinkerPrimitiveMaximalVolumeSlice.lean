module

import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeSlice
import Mathlib.Util.AssertNoSorry

/-! # Product coordinates for a fiber slice -/

open KAWA LeanGeometry.Kahler Set IsManifold
open scoped Manifold ContDiff Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n m r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  {q : X → V(m)} {y : V(m)} {P : V(n) ≃L[ℂ] (V(m) × V(r))}
  {z : OpenPartialHomeomorph X V(n)}
  {u : OpenPartialHomeomorph {x // q x = y} V(r)}

example (h : IsFiberSlice q y P z u) {x : {x // q x = y}} (hx : x ∈ u.source) :
    euclideanSplit P (maximalEuclideanChart z x.val) =
      (euclideanModelEquiv m y, euclideanModelEquiv r (u x)) := euclideanSplit_fiber_slice h hx
assert_no_sorry LeanGeometry.Kahler.euclideanSplit_fiber_slice

example (h : IsFiberSlice q y P z u) (hq : ∀ x ∈ z.source, (P (z x)).1 = q x) (v : E(r)) :
    (euclideanSplit P).symm (euclideanModelEquiv m y,v) ∈ (maximalEuclideanChart z).target ↔
      v ∈ (maximalEuclideanChart u).target := euclideanSplit_fiber_target h hq v
assert_no_sorry LeanGeometry.Kahler.euclideanSplit_fiber_target

example (h : IsFiberSlice q y P z u) {v : E(r)} (hv : v ∈ (maximalEuclideanChart u).target) :
    (maximalEuclideanChart z).symm ((euclideanSplit P).symm (euclideanModelEquiv m y,v)) =
      ((maximalEuclideanChart u).symm v).val := euclideanSplit_fiber_inverse h hv
assert_no_sorry LeanGeometry.Kahler.euclideanSplit_fiber_inverse
