module

import LeanGeometry.Geometry.Kahler.GradientEndpoint
import Mathlib.Util.AssertNoSorry

/-! # One-sided endpoint limits without a global gradient flow -/

open LeanGeometry.Kahler KAWA Set Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {a : ℝ} {γ : ℝ → X}

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    {U : Set ℝ} (hU : IsOpen U) (hI : OrdConnected U) (h0 : 0 ∈ U)
    (hγ : hs.positive.IsGradientCurveOn f γ U) :
    ∀ t ∈ closure U, ∃ y : X, Tendsto γ (𝓝[U] t) (𝓝 y) :=
  hs.exists_tendsto_of_gradient_trajectory hR hU hI h0 hγ

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    {s t : ℝ} (hs' : s < 0) (ht : 0 < t)
    (hγ : hs.positive.IsGradientCurveOn f γ (Ioo s t)) :
    ∃ y : X, Tendsto γ (𝓝[Ioo s t] t) (𝓝 y) := by
  refine hs.exists_tendsto_of_gradient_trajectory hR isOpen_Ioo ordConnected_Ioo ⟨hs',ht⟩ hγ t ?_
  rw [closure_Ioo (hs'.trans ht).ne]
  exact right_mem_Icc.mpr (hs'.trans ht).le

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_tendsto_of_gradient_trajectory
