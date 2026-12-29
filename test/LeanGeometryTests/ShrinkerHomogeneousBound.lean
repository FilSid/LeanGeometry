module

import LeanGeometry.Bridges.Kahler.ShrinkerHomogeneousBound
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Matrix Set
open scoped ContDiff Manifold

variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

example
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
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
  hs.homogeneous_differential_bound hR Φ hγ hh rate hRate hK

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {h : X → Fin m → ℂ}
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (h ∘ e.val.symm) z)
    (rate : Fin m → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (h ∘ e.val.symm) z (hs.positive.chartGradient f e z) i =
        (rate i : ℂ) * h (e.val.symm z) i)
    (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
    ∃ C > (0 : ℝ), ∀ v t, 0 ≤ t → ‖fderiv ℂ (h ∘ e.val.symm) z v‖ ^ 2 ≤
      C * (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re := by
  obtain ⟨C, hc, hb⟩ := hs.homogeneous_differential_bound hR Φ hγ hh rate hRate
    (isCompact_singleton (x := e.val.symm z))
  exact ⟨C, hc, hb e z hz rfl⟩

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.homogeneous_differential_bound
