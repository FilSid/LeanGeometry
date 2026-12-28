module

import LeanGeometry.Geometry.Kahler.TransportedVolume
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Set Real Function
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (f : FunR) (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (a b : ℝ) :
    let Q := fun x ↦ 2 * (preferredTrace w (ddC n X f).val x - n * a + b)
    ∃ ρ : ℝ → X → ℝ, Continuous (uncurry ρ) ∧
      (∀ t x, ρ t x = exp (∫ s in 0..t, Q (Φ s x))) ∧
      (∀ t x, 0 < ρ t x) ∧ (∀ x, ρ 0 x = 1) ∧
      (∀ t s x, ρ (t + s) x = ρ t (Φ s x) * ρ s x) ∧
      (∀ t x, HasDerivAt (fun s ↦ ρ s x) (Q (Φ t x) * ρ t x) t) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ t,
        exp (2 * b * t) * (rescaledMetricMatrix w Φ a e z t).det.re =
          ρ t (e.val.symm z) * (metricMatrix w e z).det.re := by
  exact hw.exists_transported_volume f Φ hγ hreg a b

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_transported_volume
