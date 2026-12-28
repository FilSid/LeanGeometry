module

import LeanGeometry.Geometry.Kahler.GradientContinuation
import Mathlib.Util.AssertNoSorry

/-! The endpoint criterion yields a unique global trajectory. Check also the local trajectories
provided by uniform local existence. -/

open LeanGeometry.Kahler KAWA Set Filter Metric
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR) (x : X) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ y in 𝓝 x, ∀ s : ℝ, ∃ γ : ℝ → X,
      γ s = y ∧ hw.IsGradientCurveOn f γ (Ioo (s - ε) (s + ε)) := by
  simpa only [Real.ball_eq_Ioo] using hw.exists_gradient_curve_near f x

variable [T2Space X]

example (hw : IsPositiveForm w) (f : FunR) (x : X) :
    ∃ (I : Set ℝ) (γ : ℝ → X), IsOpen I ∧ OrdConnected I ∧ 0 ∈ I ∧ γ 0 = x ∧
      hw.IsGradientCurveOn f γ I ∧ ∀ t ∈ closure I, t ∉ I →
        ¬ ∃ y : X, Tendsto γ (𝓝[I] t) (𝓝 y) := by
  obtain ⟨I, γ, hI, hc, hz, h₀, hγ, hmax⟩ := hw.exists_maximal_gradient_curve f x
  refine ⟨I, γ, hI, hc, hz, h₀, hγ, ?_⟩
  rintro t ht hn ⟨y, hy⟩
  obtain ⟨J, η, hJ, cJ, hsub, htJ, he, hη⟩ := hγ.extend_of_tendsto hI hc ht hy
  exact hn ((hmax J η hJ cJ (hsub hz) ((he hz).trans h₀) hη).1 htJ)

example (hw : IsPositiveForm w) (f : FunR) (x : X)
    (hl : ∀ {U : Set ℝ} {γ : ℝ → X}, IsOpen U → OrdConnected U → 0 ∈ U →
      hw.IsGradientCurveOn f γ U → ∀ t ∈ closure U, ∃ y : X, Tendsto γ (𝓝[U] t) (𝓝 y)) :
    ∃! γ : ℝ → X, γ 0 = x ∧ hw.IsGradientCurveOn f γ univ := by
  obtain ⟨γ, h₀, hγ⟩ := hw.exists_global_gradient_curve_of_tendsto f x hl
  refine ⟨γ, ⟨h₀, hγ⟩, fun η hη ↦ ?_⟩
  exact funext fun t ↦ hη.2.eqOn hγ isOpen_univ isPreconnected_univ (mem_univ 0)
    (hη.1.trans h₀.symm) (mem_univ t)

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_gradient_curve_near
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_maximal_gradient_curve
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.IsGradientCurveOn.extend_of_tendsto
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_global_gradient_curve_of_tendsto
