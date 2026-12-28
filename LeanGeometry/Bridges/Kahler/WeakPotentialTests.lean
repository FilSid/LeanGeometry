module

public import LeanGeometry.Bridges.Kahler.BoundedRepresentative

/-! # Distributional tests of the smooth restriction of a current

In the Euclidean charts use all real directions and the corresponding
complex lines. The local potential is only required to be locally
integrable on the regular part.
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Distributions

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)

/-- Distributional complex Hessian equation in regular charts. -/
@[expose] def IsWeakPotential (w : ↥(closedForms n X)) (U : Opens X) (ψ : X → ℝ) : Prop :=
  ∀ e : Chart n X,
    let D := potentialDomain e U
    let p := ψ ∘ (euclideanChart e).symm
    LocallyIntegrableOn p D volume ∧
      ∀ v (η : 𝓓(D, ℝ)), (∫ y, weakLevi η v y * p y) = ∫ y, η y * leviTestValue w e v y

end LeanGeometry.Kahler
