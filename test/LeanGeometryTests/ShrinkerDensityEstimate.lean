module

import LeanGeometry.Geometry.Kahler.FiberDensityEstimate
import Mathlib.Util.AssertNoSorry

/-! # Xu–Zhang Lemma 3.4, the determinant estimate with arbitrary fiber dimension -/

open Matrix LeanGeometry.Kahler
open scoped ComplexOrder

example (d : ℕ) (C : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (r : ℕ)
      (β H : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin d) (Fin r) ℂ)
      (D : Matrix (Fin r) (Fin r) ℂ),
      β.PosSemidef → (fromBlocks H B Bᴴ D).PosSemidef → D.PosDef →
      (β + H).trace.re ≤ C →
      0 ≤ (fromBlocks (β + H) B Bᴴ D).det.re - D.det.re * β.det.re ∧
      (fromBlocks (β + H) B Bᴴ D).det.re - D.det.re * β.det.re ≤
        L * (D.det.re * (H - B * D⁻¹ * Bᴴ).trace.re) := by
  obtain ⟨L,hL,h⟩ := exists_det_fromBlocks_sub_le_trace (Fin d) C
  exact ⟨L, hL, fun _ ↦ h⟩

assert_no_sorry LeanGeometry.Kahler.exists_det_fromBlocks_sub_le_trace
