module

import LeanGeometry.Bridges.Kahler.CompleteGradientFlow
import Mathlib.Util.AssertNoSorry

/-! Holomorphic gradient flow for an arbitrary smooth potential with global trajectories. -/

open LeanGeometry.Kahler KAWA Set
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example [T3Space X] (hw : IsPositiveForm w)
    (f : FunR)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (hcurve : ∀ x : X, ∃ γ : ℝ → X, γ 0 = x ∧ hw.IsGradientCurveOn f γ univ) :
    ∃ Φ : Flow ℝ X, ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ) ∧
      (∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
        let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
        ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z) :=
  hw.exists_gradient_flow_of_complete f ha hcurve

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_gradient_flow_of_complete
