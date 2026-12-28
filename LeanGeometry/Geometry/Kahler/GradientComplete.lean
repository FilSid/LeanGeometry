module

public import LeanGeometry.Geometry.Kahler.GradientContinuation
public import LeanGeometry.Geometry.Kahler.GradientEndpoint

/-! # Complete gradient trajectories for shrinkers with nonnegative Ricci curvature -/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Set
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

/-- The speed estimate and metric completeness furnish the endpoint
limits needed to continue the gradient trajectory indefinitely in both
time directions. -/
theorem exists_global_gradient_curve (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) (x : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ hs.positive.IsGradientCurveOn f γ univ :=
  hs.positive.exists_global_gradient_curve_of_tendsto f x fun hU hI h₀ hγ ↦
    hs.exists_tendsto_of_gradient_trajectory hR hU hI h₀ hγ

end LeanGeometry.Kahler.IsKahlerRicciShrinker
