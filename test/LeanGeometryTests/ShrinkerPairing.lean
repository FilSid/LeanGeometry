module

import LeanGeometry.Geometry.Kahler.GradientPairing
import Mathlib.Util.AssertNoSorry

/-! The cutoff pairing has an intrinsic bound in any regular chart. -/

open LeanGeometry.Kahler KAWA
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (χ u : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    Continuous (hw.gradientPair χ u) ∧
    hw.gradientPair χ u (e.val.symm z) =
      fderiv ℝ (u ∘ e.val.symm) z (hw.chartGradient χ e z) ∧
    (fderiv ℝ (χ ∘ e.val.symm) z (hw.chartGradient u e z)) ^ 2 ≤
      hw.gradientPair χ χ (e.val.symm z) * hw.gradientSq u (e.val.symm z) := by
  refine ⟨hw.gradientPair_continuous χ u, (hw.gradientPair_comm χ u _).trans
    (hw.gradientPair_apply u χ e hz), ?_⟩
  rw [← hw.gradientPair_apply χ u e hz, hw.gradientPair_self]
  exact hw.gradientPair_sq_le χ u _

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientPair
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientPair_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientPair_continuous
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientPair_comm
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientPair_self
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientPair_sq_le

example (hw : IsPositiveForm w) (f : FunR) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (v : V) : fderiv ℝ (f ∘ e.val.symm) z v ^ 2 ≤
      hw.gradientSq f (e.val.symm z) * w.val e z ![v, Complex.I • v] := by
  rw [← hw.chartGradient_pairing f e hz,hw.gradientSq_apply f e hz]
  exact hw.chartPairing_sq_le e hz _ v

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartPairing_sq_le
