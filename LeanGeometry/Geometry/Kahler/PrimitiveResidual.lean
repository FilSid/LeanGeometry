module

public import LeanGeometry.Geometry.Kahler.PrimitiveVertical

/-! # First mixed mass of a weak horizontal residual

Subtract the horizontal trace from the smooth mixed density only
after computing it in a product frame. A semidefinite residual at
the given point suffices. There is no regularity condition on the
horizontal block being subtracted.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix
open scoped ComplexOrder

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M(" k ")" => Matrix (Fin k) (Fin k) ℂ

/-- Nonnegativity and the exact Schur complement formula for the
normalized first mixed mass, pointwise in a product frame. -/
theorem horizontalMixedDensity_residual (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (J : M(n)) (hJ : Function.Injective J.mulVec) (Q A : ↥(closedForms n X))
    {β H : M(d)} {B : Matrix (Fin d) (Fin r) ℂ} {D : M(r)}
    (hQ : (Jᴴ * metricMatrix Q e z * J).submatrix σ.symm σ.symm = fromBlocks 1 0 0 0)
    (hA : (Jᴴ * metricMatrix A e z * J).submatrix σ.symm σ.symm = fromBlocks (β + H) B Bᴴ D)
    (hη : (fromBlocks H B Bᴴ D).PosSemidef) (hD : D.PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    let m := (ε ^ r)⁻¹ * horizontalMixedDensity w Q A S (e.val.symm z) -
      (ε ^ r)⁻¹ * horizontalMixedDensity w Q A T (e.val.symm z) * β.trace.re
    let b := (Jᴴ * metricMatrix w e z * J).det.re
    0 ≤ m ∧ m = (ε ^ r)⁻¹ / b * (D.det.re * (H - B * D⁻¹ * Bᴴ).trace.re) := by
  intro m b
  have hb : 0 < b :=
    (Complex.pos_iff.mp ((hw.posDef e hz).conjTranspose_mul_mul_same hJ).det_pos).1
  have ht := hw.horizontalMixedDensity_vertical σ T hT e hz J Q A hQ hA hD
  have hs : horizontalMixedDensity w Q A S (e.val.symm z) * b =
      D.det.re * (β + H - B * D⁻¹ * Bᴴ).trace.re :=
    hw.mixedDensity_schur σ hd S hS e hz J Q A hQ hA hD
  have he : m = (ε ^ r)⁻¹ / b * (D.det.re * (H - B * D⁻¹ * Bᴴ).trace.re) := by
    apply mul_right_cancel₀ hb.ne'
    unfold m
    rw [sub_mul,mul_assoc,hs,mul_right_comm _ β.trace.re,mul_assoc _ _ b,
      show horizontalMixedDensity w Q A T (e.val.symm z) * b = D.det.re from ht,
      mul_right_comm _ _ b,div_mul_cancel₀ _ hb.ne',add_sub_assoc,trace_add,Complex.add_re]
    ring
  let := hD.isUnit.invertible
  have hschur := (Matrix.PosDef.fromBlocks₂₂ H B hD).mp hη
  refine ⟨?_,he⟩
  rw [he]
  exact mul_nonneg (div_nonneg (by positivity) hb.le)
    (mul_nonneg (Complex.nonneg_iff.mp hD.det_pos.le).1
      (Complex.nonneg_iff.mp hschur.trace_nonneg).1)

end LeanGeometry.Kahler.IsPositiveForm
