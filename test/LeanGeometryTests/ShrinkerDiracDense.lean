module

import LeanGeometry.Analysis.DiracDense
import Mathlib.Util.AssertNoSorry

open LeanGeometry.DiracCompletion
open scoped InnerProductSpace

variable {S T : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T]
  (D : S →ₗ[ℂ] T) (E : T →ₗ[ℂ] S)

example (hadj : ∀ t s, ⟪t, D s⟫_ℂ = ⟪E t, s⟫_ℂ)
    (hcoer : ∃ C : ℝ, ∀ t, ‖t‖ ≤ C * ‖E t‖)
    (happrox : ∀ ℓ : T →L[ℂ] ℂ, (∀ s, ℓ (D s) = 0) → ∀ ε : ℝ, 0 < ε →
      ∃ t : T, (∀ v, ‖ℓ v - ⟪t, v⟫_ℂ‖ ≤ ε * ‖v‖) ∧
        (∀ s, ‖⟪t, D s⟫_ℂ‖ ≤ ε * ‖s‖)) :
    DenseRange D :=
  denseRange_of_adjoint_approx D E hadj hcoer happrox

example {ι : Type*} [Fintype ι]
    (hadj : ∀ t s, ⟪t, D s⟫_ℂ = ⟪E t, s⟫_ℂ)
    (hcoer : ∃ C : ℝ, ∀ t, ‖t‖ ≤ C * ‖E t‖)
    (A : ι → T →ₗ[ℂ] T) (hsum : ∀ v, ∑ i, A i v = v)
    (happrox : ∀ ℓ : T →L[ℂ] ℂ, (∀ s, ℓ (D s) = 0) → ∀ i, ∀ ε : ℝ, 0 < ε →
      ∃ t : T, (∀ v, ‖ℓ (A i v) - ⟪t, v⟫_ℂ‖ ≤ ε * ‖v‖) ∧
        (∀ s, ‖ℓ (A i (D s)) - ⟪t, D s⟫_ℂ‖ ≤ ε * ‖s‖)) :
    DenseRange D :=
  denseRange_of_local_adjoint_approx D E hadj hcoer A hsum happrox

assert_no_sorry LeanGeometry.DiracCompletion.denseRange_of_adjoint_approx
assert_no_sorry LeanGeometry.DiracCompletion.denseRange_of_local_adjoint_approx
