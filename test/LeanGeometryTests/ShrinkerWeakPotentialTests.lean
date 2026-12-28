module

import LeanGeometry.Bridges.Kahler.WeakPotentialTests
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Distributions

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)

example (w : ↥(closedForms n X)) (U : Opens X) (ψ : X → ℝ) :
    IsWeakPotential w U ψ ↔
    ∀ e : Chart n X,
      let D := potentialDomain e U
      let p := ψ ∘ (euclideanChart e).symm
      LocallyIntegrableOn p D volume ∧
        ∀ v (η : 𝓓(D, ℝ)), (∫ y, weakLevi η v y * p y) = ∫ y, η y * leviTestValue w e v y := Iff.rfl

assert_no_sorry LeanGeometry.Kahler.IsWeakPotential
