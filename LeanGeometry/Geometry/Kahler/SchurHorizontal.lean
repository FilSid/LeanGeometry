module

public import LeanGeometry.Geometry.Kahler.SchurSaturation

/-! # Horizontal directions where the rescaling preserves length

In coordinates adapted to a holomorphic submersion, lift a base vector
by orthogonal projection to the complement of the vertical space.
The original metric and the limiting form agree on this lift as soon
as their horizontal determinants agree. The result is stated back in
the original tangent coordinates of the flow.
-/

public section
namespace LeanGeometry.Kahler

open Matrix
open scoped ComplexOrder

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

private theorem pairing_change (A J : Matrix ν ν ℂ) (σ : ν ≃ ι ⊕ κ) (u v : ι ⊕ κ → ℂ) :
    star (J *ᵥ (u ∘ σ)) ⬝ᵥ (A *ᵥ (J *ᵥ (v ∘ σ))) =
      star u ⬝ᵥ ((Jᴴ * A * J).submatrix σ.symm σ.symm *ᵥ v) := by
  rw [submatrix_mulVec_equiv, Equiv.symm_symm, dotProduct_comp_equiv_symm,
    star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rfl

/-- Lift arbitrary horizontal directions. Equality of the full
pairings is tested against every tangent vector in the moving frame.
A nonzero base direction gives a nonzero tangent vector. -/
theorem horizontal_lift_of_det_eq [DecidableEq ι] [DecidableEq κ] (σ : ν ≃ ι ⊕ κ)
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
  intro v x
  obtain ⟨he,_⟩ := schur_eq_of_det_eq hA hD hT hr hd
  have hv : fromBlocks H B Bᴴ D *ᵥ v = fromBlocks A 0 0 0 *ᵥ v := by
    have h₁ : v ∘ Sum.inl = u := rfl
    have h₂ : v ∘ Sum.inr = -(D⁻¹ *ᵥ (Bᴴ *ᵥ u)) := rfl
    rw [fromBlocks_mulVec, fromBlocks_mulVec, h₁, h₂, ← he, sub_mulVec, mulVec_neg, mulVec_neg,
      mulVec_mulVec _ D D⁻¹, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit),
      one_mulVec, add_neg_cancel, zero_mulVec, zero_mulVec, zero_mulVec, add_zero, add_zero,
      ← mulVec_mulVec, ← mulVec_mulVec, sub_eq_add_neg]
  have hq (y : ι ⊕ κ → ℂ) : star (J *ᵥ (y ∘ σ)) ⬝ᵥ (G *ᵥ x) =
      star (J *ᵥ (y ∘ σ)) ⬝ᵥ (L *ᵥ x) := by
    unfold x
    rw [pairing_change, pairing_change, hG, hL, hv]
  refine ⟨?_,hq,(hq v).symm⟩
  intro hu hx
  have h : v ∘ σ = 0 := hJ (hx.trans (mulVec_zero _).symm)
  apply hu
  funext i
  have hi := congrFun h (σ.symm (.inl i))
  rw [Function.comp_apply, σ.apply_symm_apply] at hi
  exact hi

end LeanGeometry.Kahler
