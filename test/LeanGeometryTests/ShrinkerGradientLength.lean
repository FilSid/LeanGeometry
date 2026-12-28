module

import LeanGeometry.Geometry.Kahler.GradientLength
import Mathlib.Util.AssertNoSorry

/-! # An interval bound in the metric used by completeness -/

open LeanGeometry.Kahler
open KAWA Bundle Manifold Set
open scoped ContDiff Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a b B : ℝ} {γ : ℝ → X} {U : Set ℝ}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n

example (hs : IsKahlerRicciShrinker w f a)
    (g : ContMDiffRiemannianMetric J ∞ E (TangentSpace J : X → Type _))
    (hg : g.inner = realMetricAt w)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (hb : ∀ x, 2 * a * (f x + b) = hs.positive.gradientSq f x + 2 * hs.positive.scalar x)
    (hU : IsOpen U) (hγ : hs.positive.IsGradientCurveOn f γ U)
    {s t : ℝ} (hst : s ≤ t) (hi : Icc s t ⊆ U) (hB : ∀ r ∈ Icc s t, f (γ r) ≤ B) :
    letI : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (TangentSpace J : X → Type _) :=
      ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    letI : EMetricSpace X := EMetricSpace.ofRiemannianMetric J X
    edist (γ s) (γ t) ≤ ENNReal.ofReal (√(2 * a * (B + b))) * ENNReal.ofReal (t - s) :=
  hs.edist_le_of_gradient_trajectory g hg hR hb hU hγ hst hi hB

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.edist_le_of_gradient_trajectory
