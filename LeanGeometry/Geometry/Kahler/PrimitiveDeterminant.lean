module

public import LeanGeometry.Geometry.Kahler.PrimitiveDominance
public import LeanGeometry.Geometry.Kahler.PrimitiveRatio

/-! # Pointwise volume error from the normalized first trace

Subtract the vertical density times the determinant of the weak base
matrix. The full volume error is bounded by the first trace residual
with a constant depending only on the horizontal dimension and a bound
on the background density ratio.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix
open scoped ComplexOrder Manifold ContDiff

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)

/-- Bound all higher mixed error terms at once. Only the smooth
background density ratio needs an upper bound. Neither the base matrix
nor the degenerating vertical block needs a positive lower bound. -/
theorem exists_det_error_le_trace (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (W : ↥(closedForms n X)) (hW : IsPositiveForm W) (C : ℝ) :
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (e : Chart n X) (z : V(n)), z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z) →
      ∀ A : ↥(closedForms n X), IsPositiveForm A →
      ∀ β : Matrix (Fin d) (Fin d) ℂ, β.PosSemidef →
      let R := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
      let x := e.val.symm z
      (metricMatrix A e z - Rᴴ * β * R).PosSemidef →
      (metricMatrix W e z - metricMatrix A e z).PosSemidef →
      horizontalMixedDensity w Q W S x ≤ C * horizontalMixedDensity w Q W T x →
      ∀ ε : ℝ, 0 < ε →
      let V₀ := (ε ^ r)⁻¹ * horizontalMixedDensity w Q A T x
      let m := (ε ^ r)⁻¹ * horizontalMixedDensity w Q A S x - V₀ * β.trace.re
      let a := (ε ^ r)⁻¹ * mixedDensity w (fun _ ↦ A) x - V₀ * β.det.re
      0 ≤ a ∧ a ≤ L * m := by
  intro Q
  obtain ⟨L,hL,hdet⟩ := exists_det_fromBlocks_sub_le_schur d C
  refine ⟨L,hL,?_⟩
  intro e z hz hs A hA β hβ R x hdom hupp hC ε hε V₀ m a
  let D := fderiv ℂ (u ∘ e.val.symm) z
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
  let P := (Jᴴ * metricMatrix A e z * J).submatrix σ.symm σ.symm
  let H := P.toBlocks₁₁ - β
  let B := P.toBlocks₁₂
  let F := P.toBlocks₂₂
  let b := (Jᴴ * metricMatrix w e z * J).det.re
  have hb : 0 < b :=
    (Complex.pos_iff.mp ((hw.posDef e hz).conjTranspose_mul_mul_same hJ).det_pos).1
  have hsc : (β + H - B * F⁻¹ * Bᴴ).trace.re ≤ C := by
    refine hw.schur_trace_le_of_density_bound σ hd S T hS hT e hz J hJ Q W hW hQ hD ?_ hC
    rw [hfull]
    have hu' := (hupp.conjTranspose_mul_mul_same J).submatrix σ.symm
    rw [Matrix.mul_sub,Matrix.sub_mul] at hu'
    exact hu'
  obtain ⟨h₀,h₁⟩ := hdet β H B F hβ hη hD hsc
  have hv : horizontalMixedDensity w Q A T x * b = F.det.re :=
    hw.horizontalMixedDensity_vertical σ T hT e hz J Q A hQ hfull.symm hD
  have hf : mixedDensity w (fun _ ↦ A) x * b = (fromBlocks (β + H) B Bᴴ F).det.re := by
    rw [hfull]
    rw [det_submatrix_equiv_self]
    have h := hw.mixedDensity_frame (fun _ ↦ A) e hz J
    rw [mixedDet_const] at h
    exact h
  have hm : m = (ε ^ r)⁻¹ / b * (F.det.re * (H - B * F⁻¹ * Bᴴ).trace.re) :=
    (hw.horizontalMixedDensity_residual σ hd S T hS hT e hz J hJ Q A hQ hfull.symm hη hD hε).2
  have he' : a = (ε ^ r)⁻¹ / b * ((fromBlocks (β + H) B Bᴴ F).det.re - F.det.re * β.det.re) := by
    apply mul_right_cancel₀ hb.ne'
    unfold a V₀
    rw [sub_mul,mul_assoc,hf,mul_right_comm _ β.det.re,mul_assoc _ _ b,hv,mul_right_comm _ _ b,
      div_mul_cancel₀ _ hb.ne',mul_sub,mul_assoc]
  have hpos : 0 ≤ (ε ^ r)⁻¹ / b := by positivity
  rw [he',hm,mul_left_comm L]
  exact ⟨mul_nonneg hpos h₀,mul_le_mul_of_nonneg_left h₁ hpos⟩

end LeanGeometry.Kahler.IsPositiveForm
