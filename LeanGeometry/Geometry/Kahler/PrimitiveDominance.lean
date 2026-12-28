module

public import LeanGeometry.Geometry.Kahler.PrimitiveResidual
public import LeanGeometry.Geometry.Kahler.PrimitiveFrames

/-! # Trace dominance from a pulled-back matrix inequality

At a point of the total space the differential of the submersion
gives both the base block and the flat test form. A lower bound for
the smooth metric by the pulled-back base matrix therefore implies
nonnegativity of the first residual mass at that point.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix
open scoped ComplexOrder Manifold ContDiff

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)

/-- A positive semidefinite horizontal lower bound implies the first
mixed density inequality, without any regularity of the bound. -/
theorem horizontal_trace_nonneg_of_dominance (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target)
    (hs : Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    {A : ↥(closedForms n X)} (hA : IsPositiveForm A)
    {β : Matrix (Fin d) (Fin d) ℂ} (hβ : β.PosSemidef)
    (hdom : let R := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
      (metricMatrix A e z - Rᴴ * β * R).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) :
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    let x := e.val.symm z
    0 ≤ (ε ^ r)⁻¹ * horizontalMixedDensity w Q A S x -
      (ε ^ r)⁻¹ * horizontalMixedDensity w Q A T x * β.trace.re := by
  intro Q x
  let D := fderiv ℂ (u ∘ e.val.symm) z
  let R := LinearMap.toMatrix' D.toLinearMap
  obtain ⟨J,hJ,hR⟩ := exists_projection_frame σ D hs
  have he (M : Matrix (Fin d) (Fin d) ℂ) :
      (Jᴴ * (Rᴴ * M * R) * J).submatrix σ.symm σ.symm = fromBlocks M 0 0 0 := by
    have h := projection_blocks σ M
    dsimp only at h
    rw [← hR,conjTranspose_mul] at h
    simpa only [R,Matrix.mul_assoc] using h
  have hQ : (Jᴴ * metricMatrix Q e z * J).submatrix σ.symm σ.symm =
      fromBlocks 1 0 0 0 := by
    rw [show metricMatrix Q e z = Rᴴ * R from metricMatrix_flat_pullback u hu e hz]
    simpa only [Matrix.mul_one] using he 1
  have hl := hdom.conjTranspose_mul_mul_same J
  rw [Matrix.mul_sub,Matrix.sub_mul] at hl
  have hm := (hβ.conjTranspose_mul_mul_same R).conjTranspose_mul_mul_same J
  have ha := (hA.posDef e hz).conjTranspose_mul_mul_same hJ
  obtain ⟨_,hη,hD,_,hfull⟩ := horizontal_residual_blocks σ hm ha hl (he β)
  exact (hw.horizontalMixedDensity_residual σ hd S T hS hT e hz J hJ Q A hQ hfull.symm
    hη hD hε).1

end LeanGeometry.Kahler.IsPositiveForm
