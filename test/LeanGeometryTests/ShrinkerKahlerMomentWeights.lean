module

import LeanGeometry.Bridges.Kahler.KahlerMomentWeights
import Mathlib.Util.AssertNoSorry

/-! Check the joint eigencoordinates and their use on the dual-valued
quadratic moment map, including its entire common fixed subspace. -/

open LeanGeometry.Kahler KAWA Complex

variable {n : ℕ} {X H : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)} [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "V" => (Fin n → ℂ)

variable (hw : IsPositiveForm w) (e : Chart n X) {z : Fin n → ℂ} (hz : z ∈ e.val.target)
    (A : H →L[ℝ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)))
    (hc : ∀ ξ η v, A ξ (A η v) = A η (A ξ v))
    (hs : ∀ ξ u v, w.val e z ![A ξ u,v] + w.val e z ![u,A ξ v] = 0)

include hw hz hc hs

example : ∃ (S : V ≃L[ℂ] V) (β : Fin n → H →L[ℝ] ℝ),
    (∀ v ξ i, S (A ξ v) i = I * (β i ξ : ℂ) * S v i) ∧
    ∀ u v, w.val e z ![u,v] = 2 * (star (S u) ⬝ᵥ S v).im :=
  hw.exists_diagonal_moment_coordinates e hz A hc hs

example : ∃ k d : ℕ, ∃ (T : V ≃L[ℝ] ((Fin k → ℂ) × (Fin d → ℂ))) (α : Fin d → H →L[ℝ] ℝ),
    (∀ v ξ, -w.val e z ![A ξ v,v] / 2 = ∑ i, ‖(T v).2 i‖ ^ 2 * α i ξ) ∧
    (∀ v, (T v).2 = 0 ↔ ∀ ξ, A ξ v = 0) :=
  hw.exists_moment_weights e hz A hc hs

example (μ : V → H →L[ℝ] ℝ) (hμ : ∀ v ξ, μ v ξ = -w.val e z ![A ξ v,v] / 2) :
    ∃ k d : ℕ, ∃ (T : V ≃L[ℝ] ((Fin k → ℂ) × (Fin d → ℂ))) (α : Fin d → H →L[ℝ] ℝ),
      (∀ x y, μ (T.symm (x,y)) = ∑ i, ‖y i‖ ^ 2 • α i) ∧
      (∀ x ξ, A ξ (T.symm (x,0)) = 0) := by
  obtain ⟨k,d,T,α,he,h0⟩ := hw.exists_moment_weights e hz A hc hs
  refine ⟨k,d,T,α,?_,fun x ↦ (h0 _).mp (by rw [T.apply_symm_apply])⟩
  intro x y
  ext ξ
  rw [hμ,he,T.apply_symm_apply,_root_.sum_apply]
  rfl

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_diagonal_moment_coordinates
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_moment_weights
