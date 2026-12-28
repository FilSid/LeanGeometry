module

import LeanGeometry.Geometry.Kahler.PrimitiveTrace
import Mathlib.Util.AssertNoSorry

/-! # Recovering the Schur trace and its derivative in a product frame -/

open LeanGeometry.Kahler
open KAWA Matrix
open scoped ComplexOrder

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M(" k ")" => Matrix (Fin k) (Fin k) ℂ

example (hw : IsPositiveForm w) (A : Fin n → ↥(closedForms n X))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (J : M(n)) :
    mixedDensity w A (e.val.symm z) * (Jᴴ * metricMatrix w e z * J).det.re =
      (mixedDet (fun i ↦ Jᴴ * metricMatrix (A i) e z * J)).re :=
  IsPositiveForm.mixedDensity_frame hw A e hz J

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.mixedDensity_frame

example (hw : IsPositiveForm w) (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S : Finset (Fin n)) (hS : S.card = d - 1)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (J : M(n))
    (Q A : ↥(closedForms n X)) {H : M(d)} {B : Matrix (Fin d) (Fin r) ℂ} {D : M(r)}
    (hQ : (Jᴴ * metricMatrix Q e z * J).submatrix σ.symm σ.symm = fromBlocks 1 0 0 0)
    (hA : (Jᴴ * metricMatrix A e z * J).submatrix σ.symm σ.symm = fromBlocks H B Bᴴ D)
    (hD : D.PosDef) :
    (n.choose S.card : ℝ) * mixedDensity w (fun i ↦ if i ∈ S then Q else A) (e.val.symm z) *
      (Jᴴ * metricMatrix w e z * J).det.re = D.det.re * (H - B * D⁻¹ * Bᴴ).trace.re :=
  IsPositiveForm.mixedDensity_schur hw σ hd S hS e hz J Q A hQ hA hD

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.mixedDensity_schur

example (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d) (S : Finset (Fin n)) (hS : S.card = d - 1)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (J : M(n))
    (Q A R : ↥(closedForms n X)) {H Z : M(d)} {B : Matrix (Fin d) (Fin r) ℂ} {D : M(r)}
    (hQ : (Jᴴ * metricMatrix Q e z * J).submatrix σ.symm σ.symm = fromBlocks 1 0 0 0)
    (hA : (Jᴴ * metricMatrix A e z * J).submatrix σ.symm σ.symm = fromBlocks H B Bᴴ D)
    (hR : (Jᴴ * metricMatrix R e z * J).submatrix σ.symm σ.symm = fromBlocks Z 0 0 0)
    (hD : D.PosDef) :
    let F := fun i ↦ if i ∈ S then Q else A
    let L := fun i ↦ if i ∈ S then 0 else R
    (n.choose S.card : ℝ) *
      deriv (fun t : ℝ ↦ mixedDensity w (F + t • L) (e.val.symm z)) 0 *
      (Jᴴ * metricMatrix w e z * J).det.re = D.det.re * Z.trace.re :=
  IsPositiveForm.deriv_mixedDensity_schur hw σ hd S hS e hz J Q A R hQ hA hR hD

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.deriv_mixedDensity_schur
