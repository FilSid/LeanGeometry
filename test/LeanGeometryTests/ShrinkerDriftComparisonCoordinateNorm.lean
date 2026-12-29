module

import LeanGeometry.Bridges.Kahler.DriftComparisonCoordinateNorm
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix
open scoped Manifold ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (h : X → ℂ) (u v : FunR) (hu : ∀ x, u x = (h x).re) (hv : ∀ x, v x = (h x).im)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hd : DifferentiableAt ℂ (h ∘ e.val.symm) z) (r : V) :
    ‖fderiv ℂ (h ∘ e.val.symm) z r‖ ^ 2 ≤
      2 * (hw.gradientSq u (e.val.symm z) + hw.gradientSq v (e.val.symm z)) *
        (star r ⬝ᵥ (metricMatrix w e z *ᵥ r)).re :=
  hw.norm_sq_fderiv_le_of_components h u v hu hv e hz hd r

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.norm_sq_fderiv_le_of_components
