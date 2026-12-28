module

import LeanGeometry.Geometry.Kahler.MixedDensity
import Mathlib.Util.AssertNoSorry

/-! # Normalized mixed weights in the regular charts -/

open LeanGeometry.Kahler KAWA Matrix
open scoped ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (A : Fin n → ↥(closedForms n X))
local notation "V" => (Fin n → ℂ)

example (w : ↥(closedForms n X)) (σ : Equiv.Perm (Fin n)) (x : X) :
    let e := achart V x
    mixedDensity w (A ∘ σ) x = (mixedDet (fun i ↦ metricMatrix (A i) e (e.val x))).re /
      (metricMatrix w e (e.val x)).det.re := by
  rw [mixedDensity_perm]
  exact mixedDensity_apply w A x

include hw

example (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    mixedDensity w A (e.val.symm z) =
      (mixedDet (fun i ↦ (metricMatrix (A i) e z)ᵀ)).re / (metricMatrix w e z).det.re := by
  rw [mixedDet_transpose, hw.mixedDensity_chart A e hz]

example (x : X) : mixedDensity w (fun _ : Fin n ↦ w) x = 1 :=
  hw.mixedDensity_self x

example (hA : ∀ i, IsPositiveForm (A i)) :
    Continuous (mixedDensity w A) ∧ ∀ x, 0 ≤ mixedDensity w A x :=
  ⟨hw.mixedDensity_continuous A,
    hw.mixedDensity_nonneg A fun i e _ hz ↦ ((hA i).posDef e hz).posSemidef⟩

assert_no_sorry LeanGeometry.Kahler.mixedDensity
assert_no_sorry LeanGeometry.Kahler.mixedDensity_apply
assert_no_sorry LeanGeometry.Kahler.mixedDensity_perm
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.mixedDensity_chart
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.mixedDensity_continuous
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.mixedDensity_self
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.mixedDensity_nonneg
