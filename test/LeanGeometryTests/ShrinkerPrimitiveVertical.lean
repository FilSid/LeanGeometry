module

import LeanGeometry.Geometry.Kahler.PrimitiveVertical
import Mathlib.Util.AssertNoSorry

/-! # Global mixed coefficients without choosing measurable frames -/

open LeanGeometry.Kahler
open KAWA Matrix
open scoped ComplexOrder

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M(" k ")" => Matrix (Fin k) (Fin k) ℂ

assert_no_sorry LeanGeometry.Kahler.horizontalMixedDensity

example (w Q A : ↥(closedForms n X))
    (S : Finset (Fin n)) (c : ℝ) (x : X) :
    horizontalMixedDensity w Q (c • A) S x =
      c ^ (n - S.card) * horizontalMixedDensity w Q A S x :=
  horizontalMixedDensity_smul w Q A S c x

assert_no_sorry LeanGeometry.Kahler.horizontalMixedDensity_smul

example (hw : IsPositiveForm w) (Q A : ↥(closedForms n X))
    (hQ : ∀ (e : Chart n X) z, z ∈ e.val.target → (metricMatrix Q e z).PosSemidef)
    (hA : IsPositiveForm A) (S : Finset (Fin n)) :
    Continuous (horizontalMixedDensity w Q A S) ∧ ∀ x, 0 ≤ horizontalMixedDensity w Q A S x :=
  IsPositiveForm.horizontalMixedDensity_nonneg hw Q A hQ hA S

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.horizontalMixedDensity_nonneg

example (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (T : Finset (Fin n)) (hT : T.card = d)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (J : M(n))
    (Q A : ↥(closedForms n X)) {H : M(d)} {B : Matrix (Fin d) (Fin r) ℂ} {D : M(r)}
    (hQ : (Jᴴ * metricMatrix Q e z * J).submatrix σ.symm σ.symm = fromBlocks 1 0 0 0)
    (hA : (Jᴴ * metricMatrix A e z * J).submatrix σ.symm σ.symm = fromBlocks H B Bᴴ D)
    (hD : D.PosDef) :
    horizontalMixedDensity w Q A T (e.val.symm z) * (Jᴴ * metricMatrix w e z * J).det.re =
      D.det.re :=
  IsPositiveForm.horizontalMixedDensity_vertical hw σ T hT e hz J Q A hQ hA hD

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.horizontalMixedDensity_vertical

example (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (J : M(n)) (hJ : Function.Injective J.mulVec)
    (Q A R : ↥(closedForms n X)) (hA : IsPositiveForm A) {Z : M(d)}
    (hQ : (Jᴴ * metricMatrix Q e z * J).submatrix σ.symm σ.symm = fromBlocks 1 0 0 0)
    (hR : (Jᴴ * metricMatrix R e z * J).submatrix σ.symm σ.symm = fromBlocks Z 0 0 0) :
    let F := fun i ↦ if i ∈ S then Q else A
    let L := fun i ↦ if i ∈ S then 0 else R
    (n.choose S.card : ℝ) * deriv (fun t : ℝ ↦ mixedDensity w (F + t • L) (e.val.symm z)) 0 =
      horizontalMixedDensity w Q A T (e.val.symm z) * Z.trace.re :=
  IsPositiveForm.deriv_eq_horizontalMixedDensity hw σ hd S T hS hT e hz J hJ Q A R hA hQ hR

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.deriv_eq_horizontalMixedDensity
