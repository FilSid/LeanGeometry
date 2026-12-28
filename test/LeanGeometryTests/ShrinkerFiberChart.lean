module

import LeanGeometry.Geometry.Kahler.FiberChart
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Function Filter Set Topology TopologicalSpace
open scoped ContDiff Manifold

variable {n k d r : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
local notation "V(" j ")" => (Fin j → ℂ)
local notation "E(" j ")" => EuclideanSpace ℂ (Fin j)
variable [ChartedSpace V(n) X] [IsManifold 𝓘(ℂ, V(n)) ω X]
    {π : X → Y} {p : Y → V(d)}

example (σ : Fin n ≃ Fin k ⊕ Fin r)
    (hπ : IsProperMap π) (hp : Continuous p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    (e : Chart n X) {x : X} (hx : x ∈ e.val.source)
    {g : OpenPartialHomeomorph Y V(k)} (hg : IsEmbeddedChartAt p g (π x))
    (hr : π x ∈ regularValues n k π p) :
    ∃ (P : OpenPartialHomeomorph V(n) V(n)) (S : V(k) → V(n))
      (D : Opens E(n)) (B : Opens E(k)),
      e.val x ∈ P.target ∧ S (g (π x)) = e.val x ∧ euclideanModelEquiv n (P.symm (e.val x)) ∈ D ∧
      euclideanModelEquiv k (g (π x)) ∈ B ∧
      (∀ y ∈ D, let v := (euclideanModelEquiv n).symm y
        v ∈ P.source ∧ P v ∈ e.val.target ∧ ContDiffAt ℂ ω P v ∧ ContDiffAt ℂ ω P.symm (P v) ∧
        π (e.val.symm (P v)) = g.symm (horizontalProjection σ v) ∧
        euclideanModelEquiv k (horizontalProjection σ v) ∈ B) ∧
      ∀ w ∈ B, let u := (euclideanModelEquiv k).symm w
        u ∈ g.target ∧ g.symm u ∈ regularValues n k π p ∧ IsEmbeddedChartAt p g (g.symm u) ∧
        S u ∈ e.val.target ∧ S u ∈ P.target ∧ ContDiffAt ℂ ω S u ∧
        π (e.val.symm (S u)) = g.symm u ∧ euclideanModelEquiv n (P.symm (S u)) ∈ D :=
  exists_regular_product_chart σ hπ hp hh e hx hg hr

assert_no_sorry LeanGeometry.Kahler.exists_regular_product_chart
