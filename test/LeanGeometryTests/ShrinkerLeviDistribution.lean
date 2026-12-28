module

import LeanGeometry.Bridges.Kahler.LeviDistribution
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open MeasureTheory TopologicalSpace LineDeriv Distribution
open scoped Distributions ContDiff

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin n)
variable {U : Opens (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℝ}

example (hf : ContinuousOn f U) (v : E) (η : 𝓓(U, ℝ)) :
    let T := ofFun U (fun x ↦ (f x : ℂ)) volume ⊤
    (∂^{fun _ : Fin 2 ↦ v} T + ∂^{fun _ : Fin 2 ↦ Complex.I • v} T) η =
      ((2 * ∫ x, weakLevi η v x * f x : ℝ) : ℂ) := by
  exact levi_distribution_apply hf v η

assert_no_sorry LeanGeometry.Kahler.levi_distribution_apply
