module

import LeanGeometry.Geometry.Kahler.CanonicalRotation
import LeanGeometry.Geometry.Kahler.ConePotential
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Complex
open scoped Manifold ContDiff

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR)
    (Ω : PositiveVolume n X) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    {m : ℕ} (hm : 0 < m) {r : ℝ} {τ : V → ℂ}
    (ha : DifferentiableAt ℂ (hw.chartGradient f e) z)
    (ht : DifferentiableAt ℂ τ z) (hn : τ z ≠ 0)
    (hΩ : ∀ y ∈ e.val.target, Real.log (Ω.density e y) = Real.log (normSq (τ y)) / (m : ℝ))
    (he : let A := hw.chartGradient f e
          fderiv ℂ τ z (A z) + m * (LinearMap.toMatrix' (fderiv ℂ A z).toLinearMap).trace * τ z =
            r * τ z) :
    fderiv ℝ (hw.conePotential f Ω ∘ e.val.symm) z (I • hw.chartGradient f e z) = 0 :=
  hw.conePotential_rotated_zero f Ω e hz ha
    (hw.rotated_density_of_eigenform f Ω e hz hm ht hn hΩ he)

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.rotated_density_of_eigenform
