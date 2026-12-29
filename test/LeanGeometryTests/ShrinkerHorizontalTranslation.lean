module

import LeanGeometry.Bridges.Kahler.HorizontalTranslation
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Complex Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example [T3Space X] (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w) (s : FunR)
    (hpar : ∀ (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hw.chartRealGradient s e) y v = 0)
    (hu : ∀ x, hw.gradientSq s x = 1) :
    ∃ Φ : Flow ℝ X, (∀ x, hw.IsGradientCurveOn s (fun t ↦ Φ t x) univ) ∧
      (∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
        Φ t (e.val.symm z) ∈ q.val.source →
        let F := fun a ↦ q.val ∘ Φ a ∘ e.val.symm
        ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z)) ∧
      ∀ t (e : Chart n X) z, z ∈ e.val.target → ∀ u v,
        pullbackPairing w (Φ t) e z u v = w.val e z ![u,v] :=
  hw.exists_translation_flow hc s hpar hu

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_translation_flow
