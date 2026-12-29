module

import LeanGeometry.Bridges.Kahler.ShrinkerMeasureGluing
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA MeasureTheory Set TopologicalSpace
open scoped Manifold ContDiff Topology

variable {n m d r : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    [SecondCountableTopology X] {π : X → Y} {i : Y → Fin m → ℂ}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d

example
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    (hπ : IsProperMap π) (honto : Function.Surjective π) (hi : Continuous i)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    [MeasurableSpace Y] (μ ν : Measure Y)
    (h : ∀ (g : OpenPartialHomeomorph Y V(d)) (B : Opens E)
      (e : Chart n X) (R : V(d) → V(n)),
        (∃ y δ, 0 < δ ∧ (B : Set E) = Metric.ball y δ) →
        (∀ y ∈ B, let z := (euclideanModelEquiv d).symm y
          z ∈ g.target ∧ g.symm z ∈ regularValues n d π i ∧ IsEmbeddedChartAt i g (g.symm z) ∧
          R z ∈ e.val.target ∧ ContDiffAt ℂ ω R z ∧ π (e.val.symm (R z)) = g.symm z) →
        let D := g.source ∩ g ⁻¹' ((euclideanModelEquiv d) ⁻¹' (B : Set _))
        μ.restrict D = ν.restrict D) :
    μ.restrict (regularValues n d π i) = ν.restrict (regularValues n d π i) :=
  restrict_regularValues_eq_of_balls σ hπ honto hi hh μ ν h

assert_no_sorry LeanGeometry.Kahler.restrict_regularValues_eq_of_balls
