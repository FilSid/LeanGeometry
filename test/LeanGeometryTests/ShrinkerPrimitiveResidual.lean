module

import LeanGeometry.Geometry.Kahler.PrimitiveResidual
import Mathlib.Util.AssertNoSorry

/-! # First residual Schur trace at a point -/

open LeanGeometry.Kahler
open KAWA Matrix
open scoped ComplexOrder

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M(" k ")" => Matrix (Fin k) (Fin k) ℂ

example (hw : IsPositiveForm w)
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
    0 ≤ m ∧ m = (ε ^ r)⁻¹ / b * (D.det.re * (H - B * D⁻¹ * Bᴴ).trace.re) :=
  IsPositiveForm.horizontalMixedDensity_residual hw σ hd S T hS hT e hz J hJ Q A hQ hA hη hD hε

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.horizontalMixedDensity_residual
