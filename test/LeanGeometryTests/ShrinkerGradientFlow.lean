module

import LeanGeometry.Bridges.Kahler.GradientFlow
import Mathlib.Util.AssertNoSorry

/-! One flow with the regularity used for the derivative of the pullback.
Neither an existence time nor the vector field is supplied by this client. -/

open LeanGeometry.Kahler KAWA
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ Φ : Flow ℝ X,
      ContMDiff (𝓘(ℝ).prod (realEuclideanModel n)) (realEuclideanModel n) ∞ (Function.uncurry Φ) ∧
      (∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
        HasDerivAt (fun s ↦ e.val (Φ s x)) (hs.positive.chartGradient f e (e.val (Φ t x))) t) ∧
      ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
        let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
        ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z) := by
  obtain ⟨Φ,hΦ,hγ,hd⟩ := hs.exists_gradient_flow hR
  exact ⟨Φ,hΦ,fun x t ↦ (hγ x t trivial).2,hd⟩

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_gradient_flow
