module

import LeanGeometry.Geometry.Kahler.PrimitiveCoefficient
import Mathlib.Util.AssertNoSorry

/-! # The exact Schur trace coefficient of the flat base test -/

open LeanGeometry.Kahler
open Matrix KAWA
open scoped ComplexOrder

variable {n d r : ℕ}
local notation "M(" k ")" => Matrix (Fin k) (Fin k) ℂ

example (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    {Q A : M(n)} {H : M(d)} {B : Matrix (Fin d) (Fin r) ℂ} {D : M(r)}
    (hQ : Q.submatrix σ.symm σ.symm = fromBlocks 1 0 0 0)
    (hA : A.submatrix σ.symm σ.symm = fromBlocks H B Bᴴ D) (hD : D.PosDef)
    (S : Finset (Fin n)) (hS : S.card = d - 1) :
    (n.choose S.card : ℝ) * (mixedDet (fun i ↦ if i ∈ S then Q else A)).re =
      D.det.re * (H - B * D⁻¹ * Bᴴ).trace.re :=
  mixedDet_eq_schur_trace σ hd hQ hA hD S hS

assert_no_sorry LeanGeometry.Kahler.mixedDet_eq_schur_trace

example (σ : Fin n ≃ Fin d ⊕ Fin r)
    {Q A : M(n)} {H : M(d)} {B : Matrix (Fin d) (Fin r) ℂ} {D : M(r)}
    (hQ : Q.submatrix σ.symm σ.symm = fromBlocks 1 0 0 0)
    (hA : A.submatrix σ.symm σ.symm = fromBlocks H B Bᴴ D) (hD : D.PosDef)
    (S : Finset (Fin n)) (hS : S.card = d) :
    (n.choose S.card : ℝ) * (mixedDet (fun i ↦ if i ∈ S then Q else A)).re =
      D.det.re :=
  mixedDet_eq_vertical_det σ hQ hA hD S hS

assert_no_sorry LeanGeometry.Kahler.mixedDet_eq_vertical_det
