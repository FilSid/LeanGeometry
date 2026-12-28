module

public import LeanGeometry.Geometry.Kahler.ConeGradient
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The projected gradient and its length

A differential represented by the limiting Hermitian matrix is dual
to the projection of the original gradient. Idempotence then removes
the projection on the second argument, for every shrinker scale.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex
open scoped Manifold ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Projecting the soliton gradient gives the gradient of the limiting
potential and determines its squared norm from the orbit derivative. -/
theorem IsPositiveForm.chartGradient_of_projection (hw : IsPositiveForm w)
    (f G : FunR) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) {B : M}
    (hB : B.IsHermitian) (hp : ((metricMatrix w e z)⁻¹ * B) ^ 2 = (metricMatrix w e z)⁻¹ * B)
    (hg : ∀ v, fderiv ℝ (G ∘ e.val.symm) z v =
      2 * (star (hw.chartGradient f e z) ⬝ᵥ (B *ᵥ v)).re)
    {a : ℝ} (hd : fderiv ℝ (G ∘ e.val.symm) z (hw.chartGradient f e z) =
      2 * a * G (e.val.symm z)) :
    hw.chartGradient G e z = ((metricMatrix w e z)⁻¹ * B) *ᵥ hw.chartGradient f e z ∧
    hw.gradientSq G (e.val.symm z) = 2 * a * G (e.val.symm z) := by
  let A := metricMatrix w e z
  let P := A⁻¹ * B
  let Q := hw.chartGradient f e z
  let R := hw.chartGradient G e z
  have hAP : A * P = B := A.mul_nonsing_inv_cancel_left _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (hw.posDef e hz).isUnit)
  have hPA : Pᴴ * A = B := by
    simpa only [conjTranspose_mul,(metricMatrix_isHermitian w e hz).eq,hB.eq,A] using
      congrArg Matrix.conjTranspose hAP
  have hBP : B * P = B := by
    change P ^ 2 = P at hp
    rw [← hAP,Matrix.mul_assoc,← sq,hp]
  have he : R = P *ᵥ Q := by
    by_contra hn
    have h := hw e z hz _ (sub_ne_zero.mpr hn)
    have hd' := hw.chartGradient_pairing G e hz (R - P *ᵥ Q)
    rw [metricMatrix_eval w e hz, mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im,
      hg] at hd'
    rw [metricMatrix_eval w e hz, mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im,
      star_sub, sub_dotProduct, sub_re, mul_sub,hd', star_mulVec, ← dotProduct_mulVec,
      mulVec_mulVec,hPA,sub_self] at h
    exact lt_irrefl _ h
  refine ⟨he,?_⟩
  rw [hw.gradientSq_apply G e hz,hw.chartGradient_pairing G e hz,← hd,hg,hg,show hw.chartGradient G e z = P *ᵥ Q from he,
    mulVec_mulVec,hBP]

end LeanGeometry.Kahler
