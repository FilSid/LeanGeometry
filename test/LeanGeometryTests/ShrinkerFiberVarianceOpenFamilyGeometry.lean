module

import LeanGeometry.Bridges.Kahler.FiberVarianceOpenFamilyGeometry
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Set Function TopologicalSpace
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

variable {n d m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] {π : X → Y} {p : Y → V(m)}

example (hπ : IsProperMap π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    (hC : ∀ y ∈ regularValues n d π p, IsPreconnected (π ⁻¹' {y}))
    (g : OpenPartialHomeomorph Y V(d)) (B : Opens E(d)) (U : Opens X)
    (hB : ∀ y ∈ B, let v := (euclideanModelEquiv d).symm y
      v ∈ g.target ∧ g.symm v ∈ regularValues n d π p ∧ IsEmbeddedChartAt p g (g.symm v))
    (hU : ∀ x, x ∈ U ↔ π x ∈ g.source ∧ euclideanModelEquiv d (g (π x)) ∈ B) :
    let q := fun x : U ↦ g (π x.val)
    ContMDiff I(n) I(d) ω q ∧ (∀ x, Surjective (mfderiv I(n) I(d) q x)) ∧
      (∀ x, euclideanModelEquiv d (q x) ∈ B) ∧
      ∀ y : E(d), let F := {x : U // q x = (euclideanModelEquiv d).symm y}
        CompactSpace F ∧ PreconnectedSpace F :=
  regular_open_fiber_geometry hπ hh hC g B U hB hU

assert_no_sorry LeanGeometry.Kahler.regular_open_fiber_geometry
