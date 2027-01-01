module

import LeanGeometry.Geometry.Complex.ShiftedOrbitMoments
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ))

local notation "E" => (Fin n → ℂ)
local notation "I" => (H ⊕ H)
local notation "Y" => ((I → Option (Fin n)) → ℂ)

example (a : I → Option (Fin n)) (b : I → ℂ) :
    ∃ L : Y →L[ℂ] ℂ, ∀ z : E,
      fderiv ℂ (fun y ↦ ∑ g : H, ∏ i, ((a i).elim 1 (ρ g y) - b i)) z =
        L.comp (fderiv ℂ (orbitMoments ρ) z) := by
  obtain ⟨L, hL⟩ := exists_clm_orbitMoments_eq_sum_prod_sub ρ a b
  have he : (fun y ↦ ∑ g : H, ∏ i, ((a i).elim 1 (ρ g y) - b i)) = L ∘ orbitMoments ρ :=
    funext fun y ↦ (hL y).symm
  refine ⟨L, fun z ↦ ?_⟩
  have hd := (contDiff_orbitMoments ρ).differentiable (by simp) z
  rw [he, fderiv_comp z L.differentiableAt hd, L.fderiv]

assert_no_sorry exists_clm_orbitMoments_eq_sum_prod_sub

end LeanGeometry
