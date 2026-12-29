module

import LeanGeometry.Geometry.Kahler.HorizontalCoordinateLift
import Mathlib.Util.AssertNoSorry

/-! The complex coordinate lift formula holds at any rank and gives a
coordinate expansion for a tangent vector fixed by the raised form. -/

open LeanGeometry.Kahler KAWA Matrix
open scoped Manifold ContDiff

local notation "V(" j ")" => (Fin j → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example (hw : IsPositiveForm w) (p : FunR) (s : Fin d → FunR) (Z : X → V(d))
    (hnorm : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (hZ : ∀ x i, (Z x i).re = s i x)
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) (v : V(n)) :
    ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ v =
      ∑ i, fderiv ℂ (Z ∘ e.val.symm) z v i • hw.chartGradient (s i) e z :=
  hw.raised_eq_sum_of_holomorphic_coordinates p s Z hnorm hZ hhol e hz v

example (hw : IsPositiveForm w) (p : FunR) (s r : Fin d → FunR) (Z : X → V(d))
    (hnorm : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (hZ : ∀ x i, Z x i = (s i x : ℂ) + Complex.I * (r i x : ℂ))
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) (v : V(n))
    (hv : ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ v = v) :
    v = ∑ i, fderiv ℂ (Z ∘ e.val.symm) z v i • hw.chartGradient (s i) e z := by
  have hre (x : X) (i : Fin d) : (Z x i).re = s i x := by
    simp [hZ x i]
  exact hv.symm.trans (hw.raised_eq_sum_of_holomorphic_coordinates p s Z hnorm hre hhol e hz v)

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.raised_eq_sum_of_holomorphic_coordinates
