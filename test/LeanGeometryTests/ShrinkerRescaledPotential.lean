module

import LeanGeometry.Geometry.Kahler.RescaledPotential
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) :
    pullbackPairing w (Φ 0) e z u v = w.val e z ![u,v] := by
  exact pullbackPairing_zero w Φ e hz u v

example (hw : IsPositiveForm w)
    (f : FunR) {a b δ : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ δ)
    (hen : ∀ x, hw.gradientSq f x ≤ 2 * a * (f x + b))
    {P : X → X} (hc : Continuous P)
    (e q : Chart n X) {z : V} (hz : z ∈ e.val.target) (hq : P (e.val.symm z) ∈ q.val.source)
    (hd : DifferentiableAt ℂ (q.val ∘ P ∘ e.val.symm) z)
    (hf : δ * (f (P (e.val.symm z)) + b) ≤ f (e.val.symm z) + b)
    (hg : ∀ v : V, δ * pullbackPairing w P e z v (Complex.I • v) ≤
      w.val e z ![v, Complex.I • v]) :
    let H := fun y ↦ δ * (f (P (e.val.symm y)) + b)
    DifferentiableAt ℝ H z ∧ ∀ v : V,
      fderiv ℝ H z v ^ 2 ≤ 2 * a * (f (e.val.symm z) + b) * w.val e z ![v, Complex.I • v] := by
  exact hw.rescaled_differential_le f ha hl hen hc e q hz hq hd hf hg

assert_no_sorry LeanGeometry.Kahler.pullbackPairing_zero
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.rescaled_differential_le
