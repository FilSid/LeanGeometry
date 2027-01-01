module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Invariant coordinate products for a finite linear action -/

public section
namespace LeanGeometry

open scoped ContDiff Classical

/-- Summing products of coordinates over a finite group gives an analytic
invariant map. A missing coordinate contributes the constant factor one. -/
theorem contDiff_and_invariant_sum_prod_coordinates {H I : Type*} [Group H]
    [Fintype H] [Fintype I] [DecidableEq I] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ)) :
    let F := fun (x : Fin n → ℂ) (a : I → Option (Fin n)) ↦
      ∑ g : H, ∏ i, (a i).elim 1 (ρ g x)
    ContDiff ℂ ω F ∧ ∀ (g : H) x, F (ρ g x) = F x := by
  intro F
  constructor
  · refine contDiff_pi.mpr fun a ↦ ?_
    dsimp only [F]
    refine ContDiff.sum fun g _ ↦ contDiff_prod fun i _ ↦ ?_
    cases a i with
    | none => exact contDiff_const
    | some j => exact contDiff_pi.mp (ρ g).contDiff j
  · intro g x
    funext a
    dsimp only [F]
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h ↦ by
      rw [Equiv.coe_mulRight, map_mul, mul_apply_eq_comp]

end LeanGeometry
