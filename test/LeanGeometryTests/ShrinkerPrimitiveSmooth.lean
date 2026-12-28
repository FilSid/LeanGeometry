module

import LeanGeometry.Bridges.Kahler.PrimitiveSmooth
import Mathlib.Util.AssertNoSorry

/-! # Joint smoothness of any complete gradient flow and its primitive -/

open LeanGeometry.Kahler
open KAWA Set
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR) (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ) :
    ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ) :=
  IsPositiveForm.contMDiff_gradient_flow hw f Φ hγ

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.contMDiff_gradient_flow

example (hw : IsPositiveForm w) (f : FunR) (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ) (s b c : ℝ) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) ∞ (fun x ↦ c * ∫ t in 0..s, f (Φ t x) + b) :=
  IsPositiveForm.contMDiff_gradient_primitive hw f Φ hγ s b c

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.contMDiff_gradient_primitive
