module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Horizontal pullbacks and the residual matrix

Write a pullback from the base in product coordinates. Subtraction
from a positive definite metric above it produces the nonnegative
block matrix needed in the collapsing determinant estimate.
-/

public section
namespace LeanGeometry.Kahler

open Matrix
open scoped ContDiff ComplexOrder

variable {d r n : ℕ}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "M(" k ")" => Matrix (Fin k) (Fin k) ℂ

/-- Projection to the base in product coordinates ordered by σ. -/
@[expose] noncomputable def horizontalProjection (σ : Fin n ≃ Fin d ⊕ Fin r) :
    V(n) →L[ℂ] V(d) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (σ.symm (.inl i))

/-- A base matrix pulled back along the projection fills exactly the
horizontal block in the original ordering. -/
theorem projection_blocks (σ : Fin n ≃ Fin d ⊕ Fin r) (A : M(d)) :
    let J := LinearMap.toMatrix' (horizontalProjection σ).toLinearMap
    (Jᴴ * A * J).submatrix σ.symm σ.symm = fromBlocks A 0 0 0 := by
  intro J
  apply Matrix.ext
  intro i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [J, Matrix.mul_apply, LinearMap.toMatrix'_apply, horizontalProjection, Pi.single_apply]

/-- Evaluating a section on the base coordinates alone gives an
entirely horizontal pullback in a product chart. -/
theorem pullback_projection_blocks (σ : Fin n ≃ Fin d ⊕ Fin r)
    (P : V(d) → V(n)) {z : V(n)} (hP : DifferentiableAt ℂ P (horizontalProjection σ z))
    (A : M(n)) :
    let J := LinearMap.toMatrix' (fderiv ℂ (P ∘ horizontalProjection σ) z).toLinearMap
    let B := LinearMap.toMatrix' (fderiv ℂ P (horizontalProjection σ z)).toLinearMap
    (Jᴴ * A * J).submatrix σ.symm σ.symm = fromBlocks (Bᴴ * A * B) 0 0 0 := by
  intro J B
  let Q := LinearMap.toMatrix' (horizontalProjection σ).toLinearMap
  have hJ : J = B * Q := by
    unfold J
    rw [(hP.hasFDerivAt.comp z (horizontalProjection σ).hasFDerivAt).fderiv]
    exact LinearMap.toMatrix'_comp _ _
  rw [hJ,conjTranspose_mul,← projection_blocks σ (Bᴴ * A * B)]
  simp only [Q,Matrix.mul_assoc]

/-- Subtracting a horizontal lower bound preserves the vertical block.
The residual is positive semidefinite and the vertical block is positive
definite. The trace in the determinant estimate is the original
horizontal trace. -/
theorem horizontal_residual_blocks (σ : Fin n ≃ Fin d ⊕ Fin r) {β : M(d)} {A T : M(n)}
    (hA : A.PosSemidef) (hT : T.PosDef) (hle : (T - A).PosSemidef)
    (he : A.submatrix σ.symm σ.symm = fromBlocks β 0 0 0) :
    let M := T.submatrix σ.symm σ.symm
    let H := M.toBlocks₁₁ - β
    let B := M.toBlocks₁₂
    let D := M.toBlocks₂₂
    β.PosSemidef ∧ (fromBlocks H B Bᴴ D).PosSemidef ∧ D.PosDef ∧
      β + H = M.toBlocks₁₁ ∧ fromBlocks (β + H) B Bᴴ D = M := by
  intro M H B D
  have hm : M.PosDef := hT.submatrix σ.symm.injective
  have hB : Bᴴ = M.toBlocks₂₁ := Matrix.ext fun i j ↦
    hm.isHermitian.apply (.inr i) (.inl j)
  have hH : β + H = M.toBlocks₁₁ := add_sub_cancel _ _
  have hfull : fromBlocks (β + H) B Bᴴ D = M := by
    rw [hH,hB]
    exact M.fromBlocks_toBlocks
  refine ⟨?_,?_,hm.submatrix Sum.inr_injective,hH,hfull⟩
  · have h := hA.submatrix σ.symm
    rw [he] at h
    exact h.submatrix Sum.inl
  have h := hle.submatrix σ.symm
  change (M - A.submatrix σ.symm σ.symm).PosSemidef at h
  rw [he] at h
  have he' : fromBlocks H B Bᴴ D = M - fromBlocks β 0 0 0 := by
    rw [← hfull]
    apply Matrix.ext
    intro i j
    rcases i with i|i <;> rcases j with j|j <;> simp
  rw [he']
  exact h

end LeanGeometry.Kahler
