module

import LeanGeometry.Geometry.Kahler.PrimitiveFixedVertical
import Mathlib.Util.AssertNoSorry

/-! # Horizontal stationarity of the vertical determinant -/

open LeanGeometry.Kahler
open KAWA Matrix
open scoped ComplexOrder

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M(" k ")" => Matrix (Fin k) (Fin k) ℂ

example (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    (T : Finset (Fin n)) (hT : T.card = d)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (J : M(n)) (hJ : Function.Injective J.mulVec)
    (Q A R : ↥(closedForms n X)) (hA : IsPositiveForm A) {Z : M(d)}
    (hQ : (Jᴴ * metricMatrix Q e z * J).submatrix σ.symm σ.symm = fromBlocks 1 0 0 0)
    (hR : (Jᴴ * metricMatrix R e z * J).submatrix σ.symm σ.symm = fromBlocks Z 0 0 0) :
    let F := fun i ↦ if i ∈ T then Q else A
    let L := fun i ↦ if i ∈ T then 0 else R
    deriv (fun t : ℝ ↦ mixedDensity w (F + t • L) (e.val.symm z)) 0 = 0 :=
  IsPositiveForm.deriv_vertical_eq_zero hw σ T hT e hz J hJ Q A R hA hQ hR

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.deriv_vertical_eq_zero
