module

public import LeanGeometry.Geometry.Kahler.PrimitiveSchurOrder
public import LeanGeometry.Geometry.Kahler.PrimitiveVertical

/-! # Bounding horizontal traces by a background density ratio

For a positive background form the ratio of its two horizontal
mixed densities controls the Schur trace of every smaller metric.
No continuous choice of lifting frames is required.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix
open scoped ComplexOrder

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M(" k ")" => Matrix (Fin k) (Fin k) ℂ

/-- Compare the horizontal Schur trace of a smaller form to the ratio
of the two mixed coefficients of a fixed smooth positive background. -/
theorem schur_trace_le_of_density_bound (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (J : M(n))
    (hJ : Function.Injective J.mulVec)
    (Q W : ↥(closedForms n X)) (hW : IsPositiveForm W)
    {H : M(d)} {B : Matrix (Fin d) (Fin r) ℂ} {D : M(r)}
    (hQ : (Jᴴ * metricMatrix Q e z * J).submatrix σ.symm σ.symm = fromBlocks 1 0 0 0)
    (hD : D.PosDef)
    (hle : ((Jᴴ * metricMatrix W e z * J).submatrix σ.symm σ.symm -
      fromBlocks H B Bᴴ D).PosSemidef)
    {C : ℝ} (hC : horizontalMixedDensity w Q W S (e.val.symm z) ≤
      C * horizontalMixedDensity w Q W T (e.val.symm z)) :
    (H - B * D⁻¹ * Bᴴ).trace.re ≤ C := by
  let P := (Jᴴ * metricMatrix W e z * J).submatrix σ.symm σ.symm
  have hp : P.PosDef := ((hW.posDef e hz).conjTranspose_mul_mul_same hJ).submatrix σ.symm.injective
  have hF : P.toBlocks₂₂.PosDef := hp.submatrix Sum.inr_injective
  have hB : P.toBlocks₁₂ᴴ = P.toBlocks₂₁ :=
    Matrix.ext fun i j ↦ hp.isHermitian.apply (.inr i) (.inl j)
  have he : P = fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₁₂ᴴ P.toBlocks₂₂ := by
    rw [hB,P.fromBlocks_toBlocks]
  change (P - _).PosSemidef at hle
  rw [he] at hle
  have hl := (Complex.nonneg_iff.mp (posSemidef_sub_schur hD hF hle).trace_nonneg).1
  rw [Matrix.trace_sub,Complex.sub_re] at hl
  refine (sub_nonneg.mp hl).trans ?_
  have hb := (Complex.pos_iff.mp ((hw.posDef e hz).conjTranspose_mul_mul_same hJ).det_pos).1
  have h := mul_le_mul_of_nonneg_right hC hb.le
  have hs : horizontalMixedDensity w Q W S (e.val.symm z) *
      (Jᴴ * metricMatrix w e z * J).det.re = _ :=
    hw.mixedDensity_schur σ hd S hS e hz J Q W hQ he hF
  rw [hs,mul_assoc,hw.horizontalMixedDensity_vertical σ T hT e hz J Q W hQ he hF,mul_comm C] at h
  exact le_of_mul_le_mul_left h (Complex.pos_iff.mp hF.det_pos).1

end LeanGeometry.Kahler.IsPositiveForm
