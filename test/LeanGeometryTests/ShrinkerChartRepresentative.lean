module

import LeanGeometry.Geometry.Kahler.ChartRepresentative
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA MeasureTheory Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example (e : Chart n X) (x : X) : euclideanChart e x = euclideanModelEquiv n (e.val x) := rfl

example (e : Chart n X) (U : Opens X) (z : E) :
    z ∈ potentialDomain e U ↔ (euclideanModelEquiv n).symm z ∈ e.val.target ∧
      e.val.symm ((euclideanModelEquiv n).symm z) ∈ U := Iff.rfl

example (U : Opens X) (ψ : X → ℝ) (u : Chart n X → E → ℝ)
    (hc : ∀ e : Chart n X, ContinuousOn (u e) (potentialDomain e U))
    (ha : ∀ e : Chart n X, (ψ ∘ (euclideanChart e).symm) =ᵐ[(volume : Measure E).restrict (potentialDomain e U : Set E)] u e) :
    ∃ f : X → ℝ, ContinuousOn f U ∧ ∀ (e : Chart n X) x, x ∈ U → x ∈ e.val.source →
      f x = u e (euclideanChart e x) := by
  exact exists_chart_representative U ψ u hc ha

assert_no_sorry LeanGeometry.Kahler.euclideanChart
assert_no_sorry LeanGeometry.Kahler.potentialDomain
assert_no_sorry LeanGeometry.Kahler.exists_chart_representative
