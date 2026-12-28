module

import LeanGeometry.Geometry.Kahler.RicciEndomorphism
import LeanGeometry.Geometry.Kahler.VolumeVariation
import Mathlib.Util.AssertNoSorry

/-! # Infinitesimal pullback identities and the Ricci endomorphism -/

open LeanGeometry.Kahler KAWA Matrix
open scoped Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

example (hw : IsPositiveForm w) (b : ↥(closedForms n X))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (v : V) (J : M) (a : ℝ)
    (hA : fderiv ℝ (metricMatrix w e) z v + Jᴴ * metricMatrix w e z + metricMatrix w e z * J =
      (2 : ℝ) • (a • metricMatrix w e z - metricMatrix b e z))
    (hB : fderiv ℝ (metricMatrix b e) z v + Jᴴ * metricMatrix b e z + metricMatrix b e z * J = 0) :
    let P := fun y ↦ (metricMatrix w e y)⁻¹ * metricMatrix b e y
    DifferentiableAt ℝ P z ∧
      fderiv ℝ P z v = J * P z - P z * J + (2 : ℝ) • (P z ^ 2 - a • P z) :=
  hw.ricciEndomorphism_variation b e hz v J a hA hB

-- Both matrix hypotheses follow from the corresponding form identities.
example (hw : IsPositiveForm w) (b : ↥(closedForms n X))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    {U : V → V} (hU : DifferentiableAt ℂ U z) (a : ℝ)
    (hA : ∀ u v, ((2 : ℝ) • (a • w - b)).val e z ![u,v] =
      fderiv ℝ (w.val e) z (U z) ![u,v] + w.val e z ![fderiv ℝ U z u,v] +
        w.val e z ![u,fderiv ℝ U z v])
    (hB : ∀ u v, 0 = fderiv ℝ (b.val e) z (U z) ![u,v] +
      b.val e z ![fderiv ℝ U z u,v] + b.val e z ![u,fderiv ℝ U z v]) :
    let J := LinearMap.toMatrix' (fderiv ℂ U z).toLinearMap
    let P := fun y ↦ (metricMatrix w e y)⁻¹ * metricMatrix b e y
    DifferentiableAt ℝ P z ∧
      fderiv ℝ P z (U z) = J * P z - P z * J + (2 : ℝ) • (P z ^ 2 - a • P z) := by
  intro J P
  apply hw.ricciEndomorphism_variation b e hz (U z) J a
  · rw [← metricMatrix_variation w e hz hU _ hA, metricMatrix_smul, sub_eq_add_neg (a • w) b,
      ← neg_one_smul ℝ b, metricMatrix_add, metricMatrix_smul, metricMatrix_smul,
      neg_one_smul, sub_eq_add_neg]
  · rw [← metricMatrix_variation b e hz hU 0 hB, ← zero_smul ℝ b, metricMatrix_smul, zero_smul]

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ricciEndomorphism_variation
