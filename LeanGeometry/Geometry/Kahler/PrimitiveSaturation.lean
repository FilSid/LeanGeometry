module

public import LeanGeometry.Geometry.Kahler.PrimitiveDeterminant
public import LeanGeometry.Geometry.Kahler.PrimitiveVerticalPositive

/-! # Determinant saturation in adapted frames

The product of the vertical weight with the determinant of a horizontal
minorant is at most one. Equality identifies the full determinant in a
frame adapted to the submersion, even if the frame varies pointwise.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix Set
open scoped ComplexOrder Manifold ContDiff

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)

/-- A pulled-back minorant bounds the product of the vertical density
with the horizontal determinant by one in the original metric. -/
theorem vertical_mul_det_mem_Icc (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target)
    (β : Matrix (Fin d) (Fin d) ℂ) (hβ : β.PosSemidef)
    (hdom : let R := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
            (metricMatrix w e z - Rᴴ * β * R).PosSemidef) :
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    horizontalMixedDensity w Q w T (e.val.symm z) * β.det.re ∈ Icc (0 : ℝ) 1 := by
  intro Q
  have hv := (hw.vertical_density_pos σ T hT u hu hs w hw).2 (e.val.symm z)
  refine ⟨mul_nonneg hv.le (Complex.nonneg_iff.mp hβ.det_nonneg).1,?_⟩
  let x := e.val.symm z
  let C := horizontalMixedDensity w Q w S x / horizontalMixedDensity w Q w T x
  obtain ⟨_,_,h⟩ := hw.exists_det_error_le_trace σ hd S T hS hT u hu w hw C
  have h₁ := (h e z hz (hs e z hz) w hw β hβ hdom (by rw [sub_self]; exact PosSemidef.zero)
    (div_mul_cancel₀ _ hv.ne').ge 1 one_pos).1
  simpa only [one_pow,inv_one,one_mul,hw.mixedDensity_self,sub_nonneg] using h₁

/-- Saturation of the product inequality gives both block identities
for the pulled-back matrix and the ambient determinant. -/
theorem exists_frame_of_vertical_mul_det_eq_one (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (T : Finset (Fin n)) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target)
    (hs : Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    (β : Matrix (Fin d) (Fin d) ℂ) (L : Matrix (Fin n) (Fin n) ℂ)
    (hL : let R := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
          L = Rᴴ * β * R)
    (he : let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
          horizontalMixedDensity w Q w T (e.val.symm z) * β.det.re = 1) :
    ∃ J : Matrix (Fin n) (Fin n) ℂ, Function.Injective J.mulVec ∧
      let P := (Jᴴ * metricMatrix w e z * J).submatrix σ.symm σ.symm
      (Jᴴ * L * J).submatrix σ.symm σ.symm = fromBlocks β 0 0 0 ∧
      P.det.re = P.toBlocks₂₂.det.re * β.det.re := by
  let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
  let R := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
  obtain ⟨J,hJ,hR⟩ := exists_projection_frame σ _ hs
  have hb (M : Matrix (Fin d) (Fin d) ℂ) :
      (Jᴴ * (Rᴴ * M * R) * J).submatrix σ.symm σ.symm = fromBlocks M 0 0 0 := by
    have h := projection_blocks σ M
    dsimp only at h
    rw [← hR,conjTranspose_mul] at h
    simpa only [R,Matrix.mul_assoc] using h
  have hQ : (Jᴴ * metricMatrix Q e z * J).submatrix σ.symm σ.symm =
      fromBlocks 1 0 0 0 := by
    rw [show metricMatrix Q e z = Rᴴ * R from metricMatrix_flat_pullback u hu e hz]
    simpa only [Matrix.mul_one] using hb 1
  refine ⟨J,hJ,?_⟩
  intro P
  refine ⟨hL.symm ▸ hb β,?_⟩
  have hp : P.PosDef := ((hw.posDef e hz).conjTranspose_mul_mul_same hJ).submatrix σ.symm.injective
  have hD : P.toBlocks₂₂.PosDef := hp.submatrix Sum.inr_injective
  have hB : P.toBlocks₁₂ᴴ = P.toBlocks₂₁ :=
    Matrix.ext fun i j ↦ hp.isHermitian.apply (.inr i) (.inl j)
  have hP : P = fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₁₂ᴴ P.toBlocks₂₂ := by
    rw [hB,P.fromBlocks_toBlocks]
  have hv := hw.horizontalMixedDensity_vertical σ T hT e hz J Q w hQ hP hD
  rw [← hv,mul_right_comm,show horizontalMixedDensity w Q w T (e.val.symm z) * β.det.re = 1 from he,
    one_mul]
  exact congrArg Complex.re (det_submatrix_equiv_self σ.symm _)

end LeanGeometry.Kahler.IsPositiveForm
