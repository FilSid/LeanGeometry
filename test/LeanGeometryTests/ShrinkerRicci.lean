module

import LeanGeometry.Geometry.Kahler.RicciDensity
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}

example (h : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : Fin n → ℂ, v ≠ 0 →
    0 < w.val e z ![v, Complex.I • v]) (e : Chart n X) {z : Fin n → ℂ}
    (hz : z ∈ e.val.target) {a : ℝ} (ha : 0 < a) :
    ∃ H : IsPositiveForm w, H.volume.density e z = (metricMatrix w e z).det.re ∧
      0 < (metricMatrix w e z).det.re ∧ (metricMatrix w e z).PosDef ∧
      H.ricci.val e z = -localDDC (fun y ↦ Real.log (metricMatrix w e y).det.re) z ∧
      (H.smul ha).ricci = H.ricci := by
  have H : IsPositiveForm w := h
  exact ⟨H, H.volume_apply e hz, H.det_pos e hz, H.posDef e hz, H.ricci_apply e hz,
    H.ricci_smul ha⟩

example [T2Space X] [CompactSpace X] (hw : IsKahler w) :
    ∃ h : IsPositiveForm w, h.ricci = ricciForm w hw :=
  ⟨IsPositiveForm.iff_isKahler.mpr hw, IsPositiveForm.ricci_eq hw⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.volume
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ricci
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.posDef
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.det_pos
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.smul
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.volume_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ricci_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ricci_smul
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.iff_isKahler
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ricci_eq
