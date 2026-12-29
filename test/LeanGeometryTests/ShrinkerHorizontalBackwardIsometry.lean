module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardIsometry
import Mathlib.Util.AssertNoSorry

/-! The normalized derivative is a holomorphic isometry over the gradient flow. -/

open LeanGeometry.Kahler
open KAWA Matrix Filter Complex Set
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (p : FunR) (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn p (fun t ↦ Φ t x) univ)
    (hp : ∀ t x, p (Φ t x) = Real.exp (2 * t) * p x)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (t : ℝ) (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hq : Φ t (e.val.symm z) ∈ q.val.source)
    (hi : ∀ x ∈ e.val.target, let P := (metricMatrix w e x)⁻¹ * metricMatrix (ddC n X p) e x
      P ^ 2 = P)
    (hb : ∀ x ∈ e.val.target, ∀ u,
      wirtingerBar (fun y ↦ (metricMatrix w e y)⁻¹ * metricMatrix (ddC n X p) e y) x u = 0) :
    let F := q.val ∘ Φ t ∘ e.val.symm
    let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
    ∃ A : V → M, (∀ᶠ x in 𝓝 z, DifferentiableAt ℂ A x ∧ DifferentiableAt ℂ F x ∧
        ∀ v, w.val q (F x) ![A x *ᵥ v, I • (A x *ᵥ v)] = w.val e x ![v, I • v]) ∧
      ∀ v, fderiv ℂ F z v = A z *ᵥ (Real.exp t • (P *ᵥ v) + (v - P *ᵥ v)) :=
  hw.exists_holomorphic_isometry_of_homogeneous p Φ hγ hp hd t e q hz hq hi hb

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_holomorphic_isometry_of_homogeneous
