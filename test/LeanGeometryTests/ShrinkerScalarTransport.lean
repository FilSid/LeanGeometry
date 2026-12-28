module

import LeanGeometry.Geometry.Kahler.ScalarTransport
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Real Function
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (Φ : Flow ℝ X) (b t : ℝ) (x : X) :
    hw.scalarTransport Φ b t x = exp (∫ s in 0..t, -2 * (hw.scalar (Φ s x) - b)) :=
  rfl

example (hw : IsPositiveForm w)
    {f : FunR} {a : ℝ} (he : hw.ricci + ddC n X f = a • w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (r : ℕ) :
    let ρ := hw.scalarTransport Φ (a * r)
    Continuous (uncurry ρ) ∧ (∀ t x, 0 < ρ t x) ∧ (∀ x, ρ 0 x = 1) ∧
      (∀ t s x, ρ (t + s) x = ρ t (Φ s x) * ρ s x) ∧
      (∀ t x, HasDerivAt (fun s ↦ ρ s x) (-2 * (hw.scalar (Φ t x) - a * r) * ρ t x) t) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ t,
        (exp (-2 * a * t) ^ r)⁻¹ * (rescaledMetricMatrix w Φ a e z t).det.re =
          ρ t (e.val.symm z) * (metricMatrix w e z).det.re := by
  exact hw.scalarTransport_spec he Φ hγ hreg r

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.scalarTransport_spec
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.scalarTransport
