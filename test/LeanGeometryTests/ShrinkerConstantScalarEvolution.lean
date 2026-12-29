module

import LeanGeometry.Geometry.Kahler.ConstantScalarEvolution
import Mathlib.Util.AssertNoSorry

/-! Check the affine potential law and the variation of every pullback pairing. -/

open LeanGeometry.Kahler KAWA Set Real
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR)
    {a c : ℝ} (ha : a ≠ 0) (hid : ∀ x, hw.gradientSq f x = 2 * a * f x - c)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ) :
    (∀ x t, HasDerivAt (fun s ↦ f (Φ s x)) (2 * a * f (Φ t x) - c) t) ∧
    ∀ t x, f (Φ t x) = c / (2 * a) + exp (2 * a * t) * (f x - c / (2 * a)) :=
  hw.potential_eq_of_affine_gradientSq f ha hid Φ hγ

example (hw : IsPositiveForm w)
    (f : FunR) (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {a b : ℝ} (hp : ∀ t x, f (Φ t x) = b + exp (2 * a * t) * (f x - b))
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) (t : ℝ) :
    HasDerivAt (fun s ↦ pullbackPairing w (Φ s) e z u v)
      (2 * (exp (2 * a * t) * (ddC n X f).val e z ![u,v])) t ∧
    a * pullbackPairing w (Φ t) e z u v =
      a * w.val e z ![u,v] + (exp (2 * a * t) - 1) * (ddC n X f).val e z ![u,v] :=
  hw.pullbackPairing_of_shifted_homogeneous f Φ hγ hp hd e hz u v t

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.potential_eq_of_affine_gradientSq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.pullbackPairing_of_shifted_homogeneous
