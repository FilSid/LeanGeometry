module

import LeanGeometry.Geometry.Kahler.ConeGradient
import Mathlib.Util.AssertNoSorry

/-! Check the real gradient and its squared norm without assuming compactness. -/

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

example (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯) (e q : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ q.val.source) :
    let v := hw.chartGradient f e z
    (∀ u, w.val e z ![v, Complex.I • u] = fderiv ℝ (f ∘ e.val.symm) z u) ∧
    ContDiffAt ℝ ∞ (hw.chartGradient f e) z ∧
    fderiv ℂ (q.val ∘ e.val.symm) z v = hw.chartGradient f q (q.val (e.val.symm z)) ∧
    Continuous (hw.gradientSq f) ∧
    hw.gradientSq f (e.val.symm z) = w.val e z ![v, Complex.I • v] ∧
    0 ≤ hw.gradientSq f (e.val.symm z) ∧
    (hw.gradientSq f (e.val.symm z) = 0 ↔ fderiv ℝ (f ∘ e.val.symm) z = 0) :=
  ⟨hw.chartGradient_pairing f e hz, hw.chartGradient_smooth f e hz,
    hw.chartGradient_change f e q hz hx, hw.gradientSq_continuous f,
    hw.gradientSq_apply f e hz, hw.gradientSq_nonneg f _, hw.gradientSq_eq_zero_iff f e hz⟩

example [CompactSpace X] [T2Space X] (hw : IsKahler w)
    (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯) (e : Chart n X) (z : V) :
    (IsPositiveForm.iff_isKahler.mpr hw).chartGradient f e z =
      (2 : ℝ) • kahlerDual hw (globalDC n X f) e z :=
  IsPositiveForm.chartGradient_eq_kahlerDual hw f e z

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.contraction_invertible
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartGradient
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartGradient_eq_kahlerDual
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartGradient_pairing
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartGradient_smooth
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartGradient_change
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientSq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientSq_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientSq_continuous
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientSq_nonneg
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientSq_eq_zero_iff
