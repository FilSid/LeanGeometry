module

public import LeanGeometry.Geometry.Kahler.FiberDensityEstimate
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Uniform determinant estimates from the background Schur trace

The Schur complement increases with the full matrix. Thus a trace
bound on the *background* Schur complement controls the determinant
error for the whole collapsing family.
-/

public section
namespace LeanGeometry.Kahler

open Matrix
open scoped ComplexOrder

variable {d r : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ
local notation "N" => Matrix (Fin r) (Fin r) ℂ
local notation "P" => Matrix (Fin d) (Fin r) ℂ

private theorem sub_horizontal (H L : M) (B : P) (D : N) :
    fromBlocks H B Bᴴ D - fromBlocks L 0 0 0 = fromBlocks (H - L) B Bᴴ D := by
  rw [sub_eq_iff_eq_add,fromBlocks_add,sub_add_cancel,add_zero,add_zero,add_zero]

/-- The Schur complement is monotone when both vertical blocks are
positive definite. No sign condition on the horizontal blocks is needed. -/
theorem posSemidef_sub_schur {H K : M} {B C : P} {D F : N}
    (hD : D.PosDef) (hF : F.PosDef)
    (hle : (fromBlocks K C Cᴴ F - fromBlocks H B Bᴴ D).PosSemidef) :
    (K - C * F⁻¹ * Cᴴ - (H - B * D⁻¹ * Bᴴ)).PosSemidef := by
  let := hD.isUnit.invertible
  let := hF.isUnit.invertible
  let S := H - B * D⁻¹ * Bᴴ
  have h : (fromBlocks H B Bᴴ D - fromBlocks S 0 0 0).PosSemidef := by
    rw [sub_horizontal,PosDef.fromBlocks₂₂ _ _ hD,sub_right_comm]
    exact (show (S - S).PosSemidef from by rw [sub_self]; exact PosSemidef.zero)
  have ht := hle.add h
  rw [sub_add_sub_cancel,sub_horizontal,PosDef.fromBlocks₂₂ _ _ hF,sub_right_comm] at ht
  exact ht

/-- The determinant error bound needs only a trace bound on the Schur
complement, independently of the choice of horizontal lift. -/
theorem exists_det_fromBlocks_sub_le_schur (d : ℕ) (C : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {r : ℕ}
      (A H : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin d) (Fin r) ℂ)
      (D : Matrix (Fin r) (Fin r) ℂ), A.PosSemidef →
      (fromBlocks H B Bᴴ D).PosSemidef → D.PosDef →
      (A + H - B * D⁻¹ * Bᴴ).trace.re ≤ C →
      0 ≤ (fromBlocks (A + H) B Bᴴ D).det.re - D.det.re * A.det.re ∧
      (fromBlocks (A + H) B Bᴴ D).det.re - D.det.re * A.det.re ≤
        L * (D.det.re * (H - B * D⁻¹ * Bᴴ).trace.re) := by
  obtain ⟨L,hL,hbound⟩ := exists_det_fromBlocks_sub_le_trace (Fin d) C
  refine ⟨L,hL,?_⟩
  intro r A H B D hA hη hD ht
  let := hD.isUnit.invertible
  let S := H - B * D⁻¹ * Bᴴ
  have hs := (PosDef.fromBlocks₂₂ H B hD).mp hη
  have he : (fromBlocks S (0 : Matrix (Fin d) (Fin r) ℂ) 0ᴴ D).PosSemidef := by
    rw [PosDef.fromBlocks₂₂ _ _ hD,Matrix.zero_mul,Matrix.zero_mul,sub_zero]
    exact hs
  rw [add_sub_assoc] at ht
  have h := hbound A S 0 D hA he hD ht
  rw [det_fromBlocks₂₂,invOf_eq_nonsing_inv,add_sub_assoc]
  simp only [det_fromBlocks₂₂,invOf_eq_nonsing_inv,Matrix.zero_mul,sub_zero] at h
  exact h

end LeanGeometry.Kahler
