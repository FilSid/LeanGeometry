module

import LeanGeometry.Geometry.Kahler.PrimitiveRatio
import Mathlib.Util.AssertNoSorry

/-! # Schur trace bounds from a continuous ratio -/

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
    (H - B * D⁻¹ * Bᴴ).trace.re ≤ C :=
  IsPositiveForm.schur_trace_le_of_density_bound hw σ hd S T hS hT e hz J hJ Q W hW hQ hD hle hC

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.schur_trace_le_of_density_bound
