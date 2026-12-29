module

import LeanGeometry.Bridges.Kahler.DriftComparisonCoordinateFlow
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Set Matrix
open scoped ContDiff Manifold

variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [SigmaCompactSpace X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

example
    (hs : IsKahlerRicciShrinker w f a) (Φ : Flow ℝ X)
    (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (hF : ∀ t, IsCompact {x | f x ≤ t}) (hR : ∀ x, 0 ≤ hs.positive.scalar x)
    {h : X → Fin m → ℂ}
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (h ∘ e.val.symm) z)
    (rate : Fin m → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (h ∘ e.val.symm) z (hs.positive.chartGradient f e z) i =
        (rate i : ℂ) * h (e.val.symm z) i)
    {K : Set X} (hK : IsCompact K) :
    ∃ C > (0 : ℝ), ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K →
      ∀ v t, 0 ≤ t → ‖fderiv ℂ (h ∘ e.val.symm) z v‖ ^ 2 ≤
        C * (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re :=
  hs.homogeneous_differential_le_rescaled_on_compact Φ hγ hΦ hF hR hh rate hRate hK

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.homogeneous_differential_le_rescaled_on_compact
