module

import LeanGeometry.Bridges.Kahler.FiberVarianceOpenFamily
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Set Function IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

variable {n d m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] {π : X → Y} {p : Y → V(m)}

example (hπ : IsProperMap π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    (hC : ∀ y ∈ regularValues n d π p, IsPreconnected (π ⁻¹' {y}))
    (g : OpenPartialHomeomorph Y V(d)) (B : Opens E(d)) (U : Opens X) [Nonempty U]
    (hB : ∀ y ∈ B, let v := (euclideanModelEquiv d).symm y
      v ∈ g.target ∧ g.symm v ∈ regularValues n d π p ∧ IsEmbeddedChartAt p g (g.symm v))
    (hU : ∀ x, x ∈ U ↔ π x ∈ g.source ∧ euclideanModelEquiv d (g (π x)) ∈ B)
    (Ω : PositiveVolume n U) :
    let q := fun x : U ↦ g (π x.val)
    let F (y : E(d)) := {x : U // q x = (euclideanModelEquiv d).symm y}
    Continuous q ∧ (∀ x, euclideanModelEquiv d (q x) ∈ B) ∧
      ∃ (P : V(n) ≃L[ℂ] (V(d) × V(n - d))) (z : U → OpenPartialHomeomorph U V(n))
        (c : ∀ y, ChartedSpace V(n - d) (F y))
        (A : ∀ y, letI := c y
          Chart (n - d) (F y) → OpenPartialHomeomorph U V(n)),
        (∀ x, x ∈ (z x).source ∧ z x ∈ maximalAtlas I(n) ω U ∧
          ∀ v ∈ (z x).source, (P (z x v)).1 = q v) ∧
        ∀ y, letI := c y
          IsManifold I(n - d) ω (F y) ∧ CompactSpace (F y) ∧ PreconnectedSpace (F y) ∧
            (∀ x : F y, IsFiberSlice q ((euclideanModelEquiv d).symm y) P
              (z x.val) (chartAt V(n - d) x)) ∧
            (atlas V(n - d) (F y)) = Set.range (chartAt V(n - d)) ∧
            ∀ e, IsFiberSlice q ((euclideanModelEquiv d).symm y) P (A y e) e.val :=
  exists_regular_open_fiber_family hπ hh hC g B U hB hU Ω

assert_no_sorry LeanGeometry.Kahler.exists_regular_open_fiber_family
