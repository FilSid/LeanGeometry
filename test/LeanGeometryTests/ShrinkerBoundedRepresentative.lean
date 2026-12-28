module

import LeanGeometry.Bridges.Kahler.BoundedRepresentative
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "V" => (Fin n → ℂ)

example (w : ↥(closedForms n X)) (e : Chart n X) (v z : V) :
    leviTestValue w e (euclideanModelEquiv n v) (euclideanModelEquiv n z) =
      w.val e z ![v,Complex.I • v] := by
  simp only [leviTestValue, ContinuousLinearEquiv.symm_apply_apply]

example (w : ↥(closedForms n X)) (U : Opens X)
    (ψ : X → ℝ) {B : ℝ} (hb : ∀ x ∈ U, |ψ x| ≤ B)
    (h : ∀ e : Chart n X, ∃ u : E → ℝ,
      (ψ ∘ (euclideanChart e).symm) =ᵐ[(volume : Measure E).restrict (potentialDomain e U : Set E)] u ∧
      ContDiffOn ℝ 2 u (potentialDomain e U) ∧
      ∀ v y, y ∈ potentialDomain e U → weakLevi u v y = leviTestValue w e v y) :
    ∃ f : X → ℝ, ContinuousOn f U ∧ (∀ x ∈ U, |f x| ≤ B) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
        ContDiffAt ℝ 2 (f ∘ e.val.symm) z ∧ localDDC (f ∘ e.val.symm) z = w.val e z := by
  exact exists_bounded_representative w U ψ hb h

assert_no_sorry LeanGeometry.Kahler.leviTestValue
assert_no_sorry LeanGeometry.Kahler.exists_bounded_representative

example {k : WithTop ℕ∞} (hk : 2 ≤ k)
    (w : ↥(closedForms n X)) (U : Opens X)
    (ψ : X → ℝ) {B : ℝ} (hb : ∀ x ∈ U, |ψ x| ≤ B)
    (h : ∀ e : Chart n X, ∃ u : E → ℝ,
      (ψ ∘ (euclideanChart e).symm) =ᵐ[(volume : Measure E).restrict (potentialDomain e U : Set E)] u ∧
      ContDiffOn ℝ k u (potentialDomain e U) ∧
      ∀ v y, y ∈ potentialDomain e U → weakLevi u v y = leviTestValue w e v y) :
    ∃ f : X → ℝ, ContinuousOn f U ∧ (∀ x ∈ U, |f x| ≤ B) ∧
      (∀ e : Chart n X, (ψ ∘ (euclideanChart e).symm) =ᵐ[
        (volume : Measure E).restrict (potentialDomain e U : Set E)] (f ∘ (euclideanChart e).symm)) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
        ContDiffAt ℝ k (f ∘ e.val.symm) z ∧ localDDC (f ∘ e.val.symm) z = w.val e z := by
  exact exists_bounded_representative_of_order hk w U ψ hb h

assert_no_sorry LeanGeometry.Kahler.exists_bounded_representative_of_order
