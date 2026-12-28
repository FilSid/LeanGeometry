module

import LeanGeometry.Geometry.Kahler.PrimitiveHorizontal
import Mathlib.Util.AssertNoSorry

/-! # Projection pullbacks and the Schur residual -/

open LeanGeometry.Kahler
open Matrix
open scoped ContDiff ComplexOrder

variable {d r n : ℕ}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "M(" k ")" => Matrix (Fin k) (Fin k) ℂ

example (σ : Fin n ≃ Fin d ⊕ Fin r) (A : M(d)) :
    let J := LinearMap.toMatrix' (horizontalProjection σ).toLinearMap
    (Jᴴ * A * J).submatrix σ.symm σ.symm = fromBlocks A 0 0 0 :=
  projection_blocks σ A

assert_no_sorry LeanGeometry.Kahler.projection_blocks

example (σ : Fin n ≃ Fin d ⊕ Fin r)
    (P : V(d) → V(n)) {z : V(n)} (hP : DifferentiableAt ℂ P (horizontalProjection σ z))
    (A : M(n)) :
    let J := LinearMap.toMatrix' (fderiv ℂ (P ∘ horizontalProjection σ) z).toLinearMap
    let B := LinearMap.toMatrix' (fderiv ℂ P (horizontalProjection σ z)).toLinearMap
    (Jᴴ * A * J).submatrix σ.symm σ.symm = fromBlocks (Bᴴ * A * B) 0 0 0 :=
  pullback_projection_blocks σ P hP A

assert_no_sorry LeanGeometry.Kahler.pullback_projection_blocks

example (σ : Fin n ≃ Fin d ⊕ Fin r) {β : M(d)} {A T : M(n)}
    (hA : A.PosSemidef) (hT : T.PosDef) (hle : (T - A).PosSemidef)
    (he : A.submatrix σ.symm σ.symm = fromBlocks β 0 0 0) :
    let M := T.submatrix σ.symm σ.symm
    let H := M.toBlocks₁₁ - β
    let B := M.toBlocks₁₂
    let D := M.toBlocks₂₂
    β.PosSemidef ∧ (fromBlocks H B Bᴴ D).PosSemidef ∧ D.PosDef ∧
      β + H = M.toBlocks₁₁ ∧ fromBlocks (β + H) B Bᴴ D = M :=
  horizontal_residual_blocks σ hA hT hle he

assert_no_sorry LeanGeometry.Kahler.horizontal_residual_blocks
assert_no_sorry LeanGeometry.Kahler.horizontalProjection
