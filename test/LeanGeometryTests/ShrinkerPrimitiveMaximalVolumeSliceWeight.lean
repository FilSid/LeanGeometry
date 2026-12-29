module

import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeSliceWeight
import Mathlib.Util.AssertNoSorry

/-! # Exact client for maximalVolumeWeight_fiber_slice -/

open LeanGeometry.Kahler KAWA Set Filter Function MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n m r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] {q : X → V(m)} {y : V(m)}
  {P : V(n) ≃L[ℂ] (V(m) × V(r))}
  [ChartedSpace V(r) {x // q x = y}] [IsManifold I(r) ω {x // q x = y}]
  (A : Chart r {x // q x = y} → OpenPartialHomeomorph X V(n))
  (hA : ∀ e, IsFiberSlice q y P (A e) e.val)
  {z : OpenPartialHomeomorph X V(n)} {u : OpenPartialHomeomorph {x // q x = y} V(r)}

example (Ω : PositiveVolume n X)
    (h : IsFiberSlice q y P z u) (hq : ∀ x ∈ z.source, (P (z x)).1 = q x)
    {cn cr : ℝ} (hcn : 0 < cn) (hcr : 0 < cr) (x₀ : X)
    (S : Set X) (ρ : X → ℝ≥0∞) (v : E(r)) :
    let a := maximalEuclideanChart z
    let b := maximalEuclideanChart u
    let t := (euclideanSplit P).symm (euclideanModelEquiv m y,v)
    let W := a.target.indicator (fun t ↦ maximalVolumeWeight Ω z cn t *
      (S.indicator ρ) (maximalChartInverse z x₀ t))
    W t = ENNReal.ofReal (cn / cr) *
      b.target.indicator (fun v ↦ maximalVolumeWeight (inducedFiberVolume Ω A hA) u cr v *
        (S.indicator ρ) (b.symm v).val) v :=
  maximalVolumeWeight_fiber_slice A hA Ω h hq hcn hcr x₀ S ρ v
assert_no_sorry LeanGeometry.Kahler.maximalVolumeWeight_fiber_slice
