module

import LeanGeometry.Geometry.Kahler.GradientComplete
import Mathlib.Util.AssertNoSorry

/-! Read the global trajectory in any chart, at positive and negative times. -/

open LeanGeometry.Kahler KAWA Set
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) (x : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ Continuous γ ∧ ∀ t (e : Chart n X), γ t ∈ e.val.source →
      HasDerivAt (e.val ∘ γ) (hs.positive.chartGradient f e (e.val (γ t))) t := by
  obtain ⟨γ, hz, hγ⟩ := hs.exists_global_gradient_curve hR x
  exact ⟨γ, hz, continuous_iff_continuousAt.mpr (fun t ↦ (hγ t (mem_univ t)).1),
    fun t ↦ (hγ t (mem_univ t)).2⟩

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_global_gradient_curve
