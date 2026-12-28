module

import LeanGeometry.Bridges.Kahler.LeviSum
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open MeasureTheory TopologicalSpace LineDeriv Distribution
open scoped Distributions ContDiff

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℂ (Fin n)
variable {U W : Opens (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℝ}

example (hW : W ≤ U) (hf : ContinuousOn f U)
    (v : ι → E) (L : ι → E → ℝ) (hi : ∀ i, LocallyIntegrableOn (L i) U volume)
    (ht : ∀ i (φ : 𝓓(U, ℝ)), (∫ x, weakLevi φ (v i) x * f x) = ∫ x, φ x * L i x)
    (a : ι → E → ℝ) {b : ℝ}
    (hs : ∀ᵐ x ∂volume.restrict W, ∑ i, a i x * L i x = b)
    (η : 𝓓(W, ℝ)) (ψ : ι → 𝓓(W, ℝ)) (he : ∀ i x, ψ i x = a i x * η x) :
    let T := ofFun W (fun x ↦ (f x : ℂ)) volume ⊤
    (∑ i, (∂^{fun _ : Fin 2 ↦ v i} T + ∂^{fun _ : Fin 2 ↦ Complex.I • v i} T) (ψ i)) =
      ofFun W (fun _ ↦ ((2 * b : ℝ) : ℂ)) volume ⊤ η := by
  exact levi_distribution_sum hW hf v L hi ht a hs η ψ he

assert_no_sorry LeanGeometry.Kahler.levi_distribution_sum
