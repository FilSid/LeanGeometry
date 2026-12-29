module

import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeEmpty
import Mathlib.Util.AssertNoSorry

/-! # Exact client for maximalVolumeWeight_empty_fiber -/

open LeanGeometry.Kahler KAWA Set Function MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n m r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  {q : X → V(m)} {y : V(m)}
  {P : V(n) ≃L[ℂ] (V(m) × V(r))}
  {z : OpenPartialHomeomorph X V(n)}

example (Ω : PositiveVolume n X)
    (hq : ∀ x ∈ z.source, (P (z x)).1 = q x)
    (hempty : ∀ x, q x = y → x ∉ z.source)
    (cn : ℝ) (x₀ : X) (S : Set X) (ρ : X → ℝ≥0∞) (v : E(r)) :
    let a := maximalEuclideanChart z
    let t := (euclideanSplit P).symm (euclideanModelEquiv m y,v)
    a.target.indicator (fun t ↦ maximalVolumeWeight Ω z cn t *
      (S.indicator ρ) (maximalChartInverse z x₀ t)) t = 0 :=
  maximalVolumeWeight_empty_fiber Ω hq hempty cn x₀ S ρ v
assert_no_sorry LeanGeometry.Kahler.maximalVolumeWeight_empty_fiber
