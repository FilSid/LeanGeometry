module

import LeanGeometry.Geometry.Kahler.ConePotential
import LeanGeometry.Geometry.Kahler.ConeDrift
import Mathlib.Util.AssertNoSorry

/-! # The reference volume supplies the potential for the drift argument -/

open KAWA LeanGeometry.Kahler Complex
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR) (Ω : PositiveVolume n X)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    f (e.val.symm z) + volumeLogRatio Ω hw.volume (e.val.symm z) =
      f (e.val.symm z) - Real.log (metricMatrix w e z).det.re + Real.log (Ω.density e z) :=
  hw.conePotential_apply f Ω e hz

example [PreconnectedSpace X] (hw : IsPositiveForm w) (f : FunR) (Ω : PositiveVolume n X)
    (hs : hw.ricci + ddC n X f = w) (hΩ : ricciVolume Ω = 0)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (hv : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let A := hw.chartGradient f e
      fderiv ℝ (fun y ↦ Real.log (Ω.density e y)) z (I • A z) =
        2 * (LinearMap.toMatrix' (fderiv ℂ A z).toLinearMap).trace.im) :
    let φ := f + volumeLogRatio Ω hw.volume
    ∃ c d : ℝ, (∀ x, hw.gradientPair φ f x = 2 * (c + f x)) ∧
      (∀ x, hw.driftLaplacian f (φ - f) x = d) :=
  hw.exists_const_driftLaplacian hs (hw.ddC_conePotential f Ω hs hΩ) ha
    (fun e z hz ↦ hw.conePotential_rotated_zero f Ω e hz
      ((ha e z hz).differentiableAt (by simp)) (hv e z hz))

example (hw : IsPositiveForm w) (f : FunR) (Ω : PositiveVolume n X) :
    scaleVolume Ω (-(f + volumeLogRatio Ω hw.volume)) = scaleVolume hw.volume (-f) :=
  hw.scaleVolume_neg_conePotential f Ω

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.scaleVolume_neg_conePotential
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.conePotential
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.conePotential_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ddC_conePotential
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.conePotential_rotated_zero
