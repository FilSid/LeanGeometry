module

import LeanGeometry.Analysis.DiracCompletionCyclic
import Mathlib.Util.AssertNoSorry

open LeanGeometry.DiracCompletion

variable {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup T] [NormedSpace ℂ T] {p k : ℕ} {χ : ℂˣ}

example (hp : 0 < p) (hχ : χ ≠ 1)
    (D : S →ₗ[ℂ] T) (U : S →L[ℂ] S) (V : T →L[ℂ] T) (e : S)
    (hd : DenseRange D) (hrel : TotallyBounded {x : S | ‖x‖ ≤ 1 ∧ ‖D x‖ ≤ 1})
    (hcoer : ∃ C : ℝ, ∀ x, ∃ z : ℂ, ‖x - z • e‖ ≤ C * ‖D x‖)
    (hU : U ^ p = 1) (hDU : ∀ x, D (U x) = V (D x))
    (he : e ≠ 0) (hDe : D e = 0) (hUe : U e = e)
    (A B : Fin k → S →L[ℂ] S) (A' B' : Fin k → T →L[ℂ] T)
    (hAA : ∀ i j, Commute (A i) (A j)) (hBB : ∀ i j, Commute (B i) (B j))
    (hAB : ∀ i j, Commute (A i) (B j)) (hsum : ∑ i, (A i).comp (B i) = 1)
    (hAA' : ∀ i j, Commute (A' i) (A' j)) (hBB' : ∀ i j, Commute (B' i) (B' j))
    (hAB' : ∀ i j, Commute (A' i) (B' j)) (hsum' : ∑ i, (A' i).comp (B' i) = 1)
    (hA : ∀ i, U.comp (A i) = (χ : ℂ) • (A i).comp U)
    (hB : ∀ i, U.comp (B i) = (↑(χ⁻¹) : ℂ) • (B i).comp U)
    (hA' : ∀ i, V.comp (A' i) = (χ : ℂ) • (A' i).comp V)
    (hB' : ∀ i, V.comp (B' i) = (↑(χ⁻¹) : ℂ) • (B' i).comp V)
    (hKA : ∀ i, ∃ C : ℝ, ∀ x, ‖D (A i x) - A' i (D x)‖ ≤ C * ‖x‖)
    (hKB : ∀ i, ∃ C : ℝ, ∀ x, ‖D (B i x) - B' i (D x)‖ ≤ C * ‖x‖) : False :=
  false_of_cyclic_multipliers hp hχ D U V e hd hrel hcoer hU hDU he hDe hUe
    A B A' B' hAA hBB hAB hsum hAA' hBB' hAB' hsum' hA hB hA' hB' hKA hKB

assert_no_sorry LeanGeometry.DiracCompletion.false_of_cyclic_multipliers
