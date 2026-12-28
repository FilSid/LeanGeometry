module

import LeanGeometry.Geometry.Kahler.SchurHorizontal
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open Matrix
open scoped ComplexOrder

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

example [DecidableEq ι] [DecidableEq κ] (σ : ν ≃ ι ⊕ κ)
    {G L J : Matrix ν ν ℂ} {A H : Matrix ι ι ℂ} {B : Matrix ι κ ℂ} {D : Matrix κ κ ℂ}
    (hJ : Function.Injective J.mulVec)
    (hG : (Jᴴ * G * J).submatrix σ.symm σ.symm = fromBlocks H B Bᴴ D)
    (hL : (Jᴴ * L * J).submatrix σ.symm σ.symm = fromBlocks A 0 0 0)
    (hA : A.PosSemidef) (hD : D.PosDef) (hT : (fromBlocks H B Bᴴ D).PosDef)
    (hr : (fromBlocks (H - A) B Bᴴ D).PosSemidef)
    (hd : (fromBlocks H B Bᴴ D).det.re = D.det.re * A.det.re) (u : ι → ℂ) :
    let v := Sum.elim u (-(D⁻¹ *ᵥ (Bᴴ *ᵥ u)))
    let x := J *ᵥ (v ∘ σ)
    (u ≠ 0 → x ≠ 0) ∧ (∀ y, star (J *ᵥ (y ∘ σ)) ⬝ᵥ (G *ᵥ x) =
      star (J *ᵥ (y ∘ σ)) ⬝ᵥ (L *ᵥ x)) ∧ star x ⬝ᵥ (L *ᵥ x) = star x ⬝ᵥ (G *ᵥ x) := by
  exact horizontal_lift_of_det_eq σ hJ hG hL hA hD hT hr hd u

assert_no_sorry LeanGeometry.Kahler.horizontal_lift_of_det_eq
