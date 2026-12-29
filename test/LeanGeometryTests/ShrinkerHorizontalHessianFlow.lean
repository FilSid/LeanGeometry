module

import LeanGeometry.Geometry.Kahler.HorizontalHessianFlow
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Real Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (p : FunR) (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn p (fun t ↦ Φ t x) univ)
    (hp : ∀ t x, p (Φ t x) = exp (2 * t) * p x)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) (t : ℝ) :
    pullbackPairing w (Φ t) e z u v =
      w.val e z ![u,v] + (exp (2 * t) - 1) * (ddC n X p).val e z ![u,v] :=
  hw.pullbackPairing_of_homogeneous p Φ hγ hp hd e hz u v t

example (hw : IsPositiveForm w)
    (p : FunR) (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn p (fun t ↦ Φ t x) univ)
    (hp : ∀ t x, p (Φ t x) = exp (2 * t) * p x)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (t : ℝ) (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hq : Φ t (e.val.symm z) ∈ q.val.source)
    (hP : let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
          P ^ 2 = P) :
    let F := q.val ∘ Φ t ∘ e.val.symm
    let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
    let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
    let Q := (metricMatrix w q (F z))⁻¹ * metricMatrix (ddC n X p) q (F z)
    J * P = Q * J ∧
      ∃ L : V →L[ℝ] V,
        (∀ v, w.val q (F z) ![L v, Complex.I • L v] = w.val e z ![v, Complex.I • v]) ∧
        ∀ v, fderiv ℂ F z v = L (exp t • (P *ᵥ v) + (v - P *ᵥ v)) :=
  hw.exists_isometry_of_homogeneous p Φ hγ hp hd t e q hz hq hP

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.pullbackPairing_of_homogeneous
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_isometry_of_homogeneous
