module

import LeanGeometry.Bridges.Kahler.WeakPotential
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler MeasureTheory TopologicalSpace
open scoped Distributions ContDiff

variable {n : ℕ} {U : Opens (EuclideanSpace ℂ (Fin n))}
local notation "E" => EuclideanSpace ℂ (Fin n)

example {ψ φ : E → ℝ} {H : E → E → ℝ}
    (hψ : LocallyIntegrableOn ψ U volume) (hφ : ContDiffOn ℝ ∞ φ U)
    (hH : ∀ v x, x ∈ U → weakLevi φ v x = H v x)
    (heq : ∀ v (η : 𝓓(U, ℝ)), (∫ x, weakLevi η v x * ψ x) = ∫ x, η x * H v x) :
    ∃ ψ' : E → ℝ, ψ =ᵐ[volume.restrict U] ψ' ∧ ContDiffOn ℝ ∞ ψ' U ∧
      ∀ v x, x ∈ U → weakLevi ψ' v x = H v x :=
  exists_contDiffOn_of_weakLevi hψ hφ hH heq

assert_no_sorry LeanGeometry.Kahler.exists_contDiffOn_of_weakLevi
