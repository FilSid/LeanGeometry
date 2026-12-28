module

import LeanGeometry.Geometry.Kahler.PrimitiveSchurOrder
import Mathlib.Util.AssertNoSorry

/-! # Comparison and determinant estimates for the Schur complement -/

open LeanGeometry.Kahler
open Matrix
open scoped ComplexOrder

variable {d r : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ
local notation "N" => Matrix (Fin r) (Fin r) ℂ
local notation "P" => Matrix (Fin d) (Fin r) ℂ

example {H K : M} {B C : P} {D F : N}
    (hD : D.PosDef) (hF : F.PosDef)
    (hle : (fromBlocks K C Cᴴ F - fromBlocks H B Bᴴ D).PosSemidef) :
    (K - C * F⁻¹ * Cᴴ - (H - B * D⁻¹ * Bᴴ)).PosSemidef :=
  posSemidef_sub_schur hD hF hle

assert_no_sorry LeanGeometry.Kahler.posSemidef_sub_schur

example (d : ℕ) (C : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {r : ℕ}
      (A H : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin d) (Fin r) ℂ)
      (D : Matrix (Fin r) (Fin r) ℂ), A.PosSemidef →
      (fromBlocks H B Bᴴ D).PosSemidef → D.PosDef →
      (A + H - B * D⁻¹ * Bᴴ).trace.re ≤ C →
      0 ≤ (fromBlocks (A + H) B Bᴴ D).det.re - D.det.re * A.det.re ∧
      (fromBlocks (A + H) B Bᴴ D).det.re - D.det.re * A.det.re ≤
        L * (D.det.re * (H - B * D⁻¹ * Bᴴ).trace.re) :=
  exists_det_fromBlocks_sub_le_schur d C

assert_no_sorry LeanGeometry.Kahler.exists_det_fromBlocks_sub_le_schur
