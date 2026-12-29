module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardLength
import Mathlib.Util.AssertNoSorry

/-! The radial equation gives exact scaling and a trajectory distance estimate. -/

open LeanGeometry.Kahler
open KAWA Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {γ : ℝ → X} {U : Set ℝ}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (p : FunR)
    (hp : ∀ x, hw.gradientSq p x = 2 * p x)
    (hU : IsOpen U) (hI : OrdConnected U) (h₀ : 0 ∈ U)
    (hγ : hw.IsGradientCurveOn p γ U) {t : ℝ} (ht : t ∈ U) :
    p (γ t) = Real.exp (2 * t) * p (γ 0) :=
  hw.potential_eq_exp_mul_of_gradientSq p hp hU hI h₀ hγ ht

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.potential_eq_exp_mul_of_gradientSq

example [T3Space X]
    (hw : IsPositiveForm w) (p : FunR)
    (g : ContMDiffRiemannianMetric J ∞ E (TangentSpace J : X → Type _))
    (hg : g.inner = realMetricAt w) (hp : ∀ x, hw.gradientSq p x = 2 * p x)
    (hU : IsOpen U) (hI : OrdConnected U) (h₀ : 0 ∈ U)
    (hγ : hw.IsGradientCurveOn p γ U) {s t : ℝ} (hs : s ∈ U) (ht : t ∈ U) (hst : s ≤ t) :
    letI : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (TangentSpace J : X → Type _) :=
      ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    letI : EMetricSpace X := EMetricSpace.ofRiemannianMetric J X
    edist (γ s) (γ t) ≤ ENNReal.ofReal ((Real.exp t - Real.exp s) * √(2 * p (γ 0))) :=
  hw.edist_le_exp_sub_of_gradientSq p g hg hp hU hI h₀ hγ hs ht hst

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.edist_le_exp_sub_of_gradientSq
