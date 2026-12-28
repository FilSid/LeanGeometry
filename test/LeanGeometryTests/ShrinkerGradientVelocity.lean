module

import LeanGeometry.Geometry.Kahler.GradientVelocity
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Util.AssertNoSorry

/-! # Chart equation and the real tangent velocity -/

open KAWA LeanGeometry.Kahler Bundle Manifold Filter
open scoped ContDiff Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR) (γ : ℝ → X) (hc : ∀ t, ContinuousAt γ t)
    (hd : ∀ t, ∀ e : Chart n X, γ t ∈ e.val.source →
      HasDerivAt (e.val ∘ γ) (hw.chartGradient f e (e.val (γ t))) t) :
    IsMIntegralCurve (I := J) γ (fun x ↦ (euclideanModelEquiv n
      (hw.chartGradient f (achart V x) (chartAt V x x)) : TangentSpace J x)) ∧
      ContMDiff 𝓘(ℝ) J 1 γ :=
  ⟨fun t ↦ hasMFDerivAt_iff_chart_velocity.mpr
    ⟨hc t, hd t (achart V (γ t)) (mem_chart_source _ _)⟩,
   fun t ↦ hw.contMDiffAt_of_gradient_trajectory f (hc t) (Eventually.of_forall hd)⟩

example (hw : IsPositiveForm w) (f : FunR)
    (g : ContMDiffRiemannianMetric J ∞ E (TangentSpace J : X → Type _))
    (hg : g.inner = realMetricAt w) {γ : ℝ → X} {t : ℝ} (hc : ContinuousAt γ t)
    (hd : ∀ e : Chart n X, γ t ∈ e.val.source →
      HasDerivAt (e.val ∘ γ) (hw.chartGradient f e (e.val (γ t))) t) :
    letI : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
    (mfderiv 𝓘(ℝ) J γ t 1 : E) =
      euclideanModelEquiv n (hw.chartGradient f (achart V (γ t)) (chartAt V (γ t) (γ t))) ∧
    ‖mfderiv 𝓘(ℝ) J γ t 1‖ₑ = ENNReal.ofReal (√(hw.gradientSq f (γ t))) :=
  ⟨mfderiv_of_chart_velocity hc (hd (achart V (γ t)) (mem_chart_source _ _)),
   hw.eNorm_mfderiv_of_gradient_trajectory g hg f hc hd⟩

assert_no_sorry LeanGeometry.Kahler.hasMFDerivAt_iff_chart_velocity
assert_no_sorry LeanGeometry.Kahler.mfderiv_of_chart_velocity
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.eNorm_mfderiv_of_gradient_trajectory
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.contMDiffAt_of_gradient_trajectory
