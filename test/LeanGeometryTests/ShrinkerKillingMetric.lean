module

import LeanGeometry.Bridges.Kahler.ShrinkerKillingMetric
import Mathlib.Util.AssertNoSorry

/-! Verify the tangent pairing and distances for the very same Kähler form. -/

open LeanGeometry.Kahler KAWA Bundle Manifold Set
open scoped ContDiff Manifold

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "I" => 𝓘(ℂ, V)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example {P : X → X} (hd : ContMDiff J J ∞ P) (hh : ContMDiff I I ω P)
    (hp : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ u v : V,
      pullbackPairing w P e z u v = w.val e z ![u,v])
    (x : X) (u v : TangentSpace J x) :
    realMetricAt w (P x) (mfderiv J J P x u) (mfderiv J J P x v) = realMetricAt w x u v :=
  realMetricAt_mfderiv_of_pullbackPairing hd hh hp x u v

variable [T3Space X]

noncomputable example (hw : IsPositiveForm w) : EMetricSpace X := hw.toEMetricSpace

example (hw : IsPositiveForm w) (hc : IsCompleteMetric w) :
    letI := hw.toEMetricSpace
    CompleteSpace X :=
  hw.completeSpace hc

example (hw : IsPositiveForm w)
    (g : ContMDiffRiemannianMetric J ∞ E (TangentSpace J : X → Type _))
    (hg : g.inner = realMetricAt w) :
    letI : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (TangentSpace J : X → Type _) :=
      ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    hw.toEMetricSpace = EMetricSpace.ofRiemannianMetric J X :=
  hw.toEMetricSpace_eq g hg

example (hw : IsPositiveForm w)
    (g : ContMDiffRiemannianMetric J ∞ E (TangentSpace J : X → Type _))
    (hg : g.inner = realMetricAt w) (f : FunR) (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hsm : ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ))
    (hh : ∀ t, ContMDiff I I ω (Φ t)) (t : ℝ) (x y : X) :
    letI : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
    riemannianEDist J (Φ t x) (Φ t y) = riemannianEDist J x y :=
  hw.isometry_rotated_gradient_flow g hg f Φ hγ hsm hh t x y

assert_no_sorry LeanGeometry.Kahler.realMetricAt_mfderiv_of_pullbackPairing
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.toEMetricSpace
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.toEMetricSpace_eq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.completeSpace
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.isometry_rotated_gradient_flow
