module

import LeanGeometry.Analysis.Matrix.CompactHermitianBounds
import LeanGeometry.LinearAlgebra.DiracExteriorDerivative
import LeanGeometry.LinearAlgebra.DiracExteriorPosDef
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Exterior Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise

example {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {G : X → Matrix ι ι ℂ} (hG : ContinuousOn G K)
    (hpos : ∀ x ∈ K, (G x).PosDef) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x ∈ K, ∀ v : ι → ℂ,
      c * (∑ i, ‖v i‖ ^ 2) ≤ (star v ⬝ᵥ G x *ᵥ v).re ∧
        (star v ⬝ᵥ G x *ᵥ v).re ≤ C * (∑ i, ‖v i‖ ^ 2) :=
  hK.exists_pos_bounds_re_dotProduct_mulVec hG hpos

example {ι κ : Type*} [Fintype ι] [Fintype κ] (G : Matrix ι ι ℂ) (H : Matrix κ κ ℂ)
    (D : ι → κ → ℂ) :
    let v : ι × κ → ℂ := fun p ↦ D p.1 p.2
    star v ⬝ᵥ (G ⊗ₖ H) *ᵥ v = ∑ i, ∑ j, G i j * (star (D i) ⬝ᵥ H *ᵥ D j) :=
  star_dotProduct_kronecker_mulVec G H D

example {n : ℕ} {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {G : X → M n} (hG : ContinuousOn G K) (hpos : ∀ x ∈ K, (G x).PosDef) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x ∈ K, ∀ D : Fin n → Finset (Fin n) → ℂ,
      let q := (∑ i, star (D i) ⬝ᵥ lift (G x) *ᵥ (∑ j, (G x)⁻¹ i j • D j)).re
      c * (∑ i, ∑ k, ‖D i k‖ ^ 2) ≤ q ∧ q ≤ C * (∑ i, ∑ k, ‖D i k‖ ^ 2) := by
  have hGinv : ContinuousOn (fun x ↦ (G x)⁻¹) K := by
    intro x hx
    have hinv : ContinuousAt (fun A : M n ↦ A⁻¹) (G x) :=
      continuousAt_matrix_inv (G x)
        (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hpos x hx).det_pos.ne')
    exact hinv.comp_continuousWithinAt (hG x hx)
  obtain ⟨c, hc, C, hC, hbounds⟩ := hK.exists_pos_bounds_kronecker hGinv
    ((contDiff_lift n).continuous.comp_continuousOn hG)
    (fun x hx ↦ (hpos x hx).inv) (fun x hx ↦ lift_posDef (hpos x hx))
  refine ⟨c, hc, C, hC, fun x hx D ↦ ?_⟩
  simpa only [Function.comp_apply, Matrix.mulVec_sum, dotProduct_sum, Matrix.mulVec_smul,
    dotProduct_smul, smul_eq_mul]
    using hbounds x hx D

assert_no_sorry IsCompact.exists_pos_bounds_re_dotProduct_mulVec
assert_no_sorry LeanGeometry.star_dotProduct_kronecker_mulVec
assert_no_sorry IsCompact.exists_pos_bounds_kronecker
