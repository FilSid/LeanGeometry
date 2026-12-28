module

import LeanGeometry.Geometry.Kahler.ProjectionGradient
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Complex
open scoped Manifold ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (f G : FunR) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) {B : M}
    (hB : B.IsHermitian) (hp : ((metricMatrix w e z)⁻¹ * B) ^ 2 = (metricMatrix w e z)⁻¹ * B)
    (hg : ∀ v, fderiv ℝ (G ∘ e.val.symm) z v =
      2 * (star (hw.chartGradient f e z) ⬝ᵥ (B *ᵥ v)).re)
    {a : ℝ} (hd : fderiv ℝ (G ∘ e.val.symm) z (hw.chartGradient f e z) =
      2 * a * G (e.val.symm z)) :
    hw.chartGradient G e z = ((metricMatrix w e z)⁻¹ * B) *ᵥ hw.chartGradient f e z ∧
    hw.gradientSq G (e.val.symm z) = 2 * a * G (e.val.symm z) := by
  exact hw.chartGradient_of_projection f G e hz hB hp hg hd

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartGradient_of_projection
