module

import LeanGeometry.Geometry.Kahler.PrimitiveVelocity
import Mathlib.Util.AssertNoSorry

/-! Spatial and temporal derivatives, and the resulting gradient line limit. -/

open LeanGeometry.Kahler
open Filter Set KAWA Real
open scoped Topology Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (a b t : ℝ) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hreg : ∀ q : Chart n X, Φ t (e.val.symm z) ∈ q.val.source →
      ContDiffAt ℂ 2 (q.val ∘ Φ t ∘ e.val.symm) z) :
    let F (s : ℝ) (y : V) := exp (-2 * a * s) * (f (Φ s (e.val.symm y)) + b)
    let Q := hw.chartGradient f e z
    let H := fun v ↦ exp (-2 * a * t) * pullbackPairing w (Φ t) e z Q (Complex.I • v)
    ContDiffAt ℝ 2 (F t) z ∧ (∀ v, fderiv ℝ (F t) z v = H v) ∧
      HasDerivAt (fun s ↦ F s z) (H Q - 2 * a * F t z) t :=
  hw.rescaled_potential_derivative f Φ hγ a b t e hz hreg

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.rescaled_potential_derivative

example (hw : IsPositiveForm w) (f : FunR)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {a b c : ℝ} (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hreg : ∀ t : ℝ, ∀ q : Chart n X, Φ t (e.val.symm z) ∈ q.val.source →
      ContDiffAt ℂ 2 (q.val ∘ Φ t ∘ e.val.symm) z)
    (hlim : Tendsto (fun t ↦ exp (-2 * a * t) * (f (Φ t (e.val.symm z)) + b)) atTop (𝓝 c)) :
    let Q := hw.chartGradient f e z
    let H (t : ℝ) := exp (-2 * a * t) * pullbackPairing w (Φ t) e z Q (Complex.I • Q)
    Antitone H → (∀ t, 0 ≤ H t) → Tendsto H atTop (𝓝 (2 * a * c)) :=
  hw.tendsto_rescaled_gradient_pairing f Φ hγ e hz hreg hlim

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.tendsto_rescaled_gradient_pairing
