module

import LeanGeometry.Geometry.Kahler.ChernDerivative
import Mathlib.Util.AssertNoSorry

open KAWA Matrix
open scoped Matrix.Norms.Elementwise
variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

assert_no_sorry KAWA.chernCovDerivative
assert_no_sorry KAWA.chernCovDerivative_change

example (Γ : Fin n → Mat) (R : V → Fin n → Fin n → Mat) (z : V) (a k l : Fin n) :
    chernCovDerivative Γ R z a k l =
      wirtinger (fun y ↦ R y k l) z (Pi.single a 1) + Γ a * R z k l -
      R z k l * Γ a - ∑ i, Γ a i k • R z i l := rfl

example (Γ B : Fin n → Mat) (R : V → Fin n → Fin n → Mat) (z : V) (a k l : Fin n) :
    let D := fun i ↦ Γ i - B i
    chernCovDerivative Γ R z a k l = chernCovDerivative B R z a k l +
      D a * R z k l - R z k l * D a - ∑ i, D a i k • R z i l :=
  chernCovDerivative_change Γ B R z a k l

-- Specialize to the derivative of background curvature along a second metric.
example {X : Type*} [TopologicalSpace X] [ChartedSpace V X]
    (b g : ↥(closedForms n X)) (e : Chart n X) (z : V) (a k l : Fin n) :
    let R := chernCurvature b e
    let D := fun i ↦ chernSymbol g e z i - chernSymbol b e z i
    chernCovDerivative (chernSymbol g e z) R z a k l =
      chernCovDerivative (chernSymbol b e z) R z a k l + D a * R z k l -
        R z k l * D a - ∑ i, D a i k • R z i l :=
  chernCovDerivative_change _ _ _ _ _ _ _
