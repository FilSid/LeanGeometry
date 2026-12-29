module

import LeanGeometry.Bridges.Kahler.LeviElliptic
import Mathlib.Util.AssertNoSorry

/-! A positive symbol and a distributional test equation imply smoothness. -/

open LeanGeometry.Kahler
open MeasureTheory TopologicalSpace LineDeriv Distribution
open scoped Distributions ContDiff RealInnerProductSpace

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin n)
variable {U : Opens (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℝ}

example {ι : Type*} [Fintype ι] (hf : ContinuousOn f U)
    (v : ι → E) (c : ι → E → ℝ) (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hp : ∀ x ∈ U, ∀ ξ : E, ξ ≠ 0 →
      0 < ∑ i, c i x * (⟪v i, ξ⟫ ^ 2 + ⟪Complex.I • v i, ξ⟫ ^ 2))
    {b : ℝ} (ht : ∀ (η : 𝓓(U, ℝ)) (ψ : ι → 𝓓(U, ℝ)), (∀ i x, ψ i x = c i x * η x) →
      let T := ofFun U (fun x ↦ (f x : ℂ)) volume ⊤
      (∑ i, (∂^{fun _ : Fin 2 ↦ v i} T + ∂^{fun _ : Fin 2 ↦ Complex.I • v i} T) (ψ i)) =
        ofFun U (fun _ ↦ ((2 * b : ℝ) : ℂ)) volume ⊤ η) :
    ContDiffOn ℝ ∞ f U :=
  contDiffOn_of_levi_distribution_sum hf v c hc hp ht

assert_no_sorry LeanGeometry.Kahler.contDiffOn_of_levi_distribution_sum
