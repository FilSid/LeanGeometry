module

import LeanGeometry.Geometry.Kahler.GradientTrajectory
import Mathlib.Util.AssertNoSorry

/-! Two local trajectories meeting at a common time agree on their overlap. -/

open LeanGeometry.Kahler KAWA Set
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR) (γ : ℝ → X) {t : ℝ} (hc : ContinuousAt γ t)
    (hd : let e := achart V (γ t)
          HasDerivAt (e.val ∘ γ) (hw.chartGradient f e (e.val (γ t))) t)
    (q : Chart n X) (hq : γ t ∈ q.val.source) :
    HasDerivAt (q.val ∘ γ) (hw.chartGradient f q (q.val (γ t))) t :=
  hw.hasDerivAt_gradient_change f γ (achart V (γ t)) q (mem_chart_source _ _) hq hc hd

example [T2Space X] (hw : IsPositiveForm w) (f : FunR) (γ δ : ℝ → X)
    (I J : Set ℝ) (hI : IsOpen I) (hJ : IsOpen J)
    (hcI : OrdConnected I) (hcJ : OrdConnected J)
    (hγ : ∀ t ∈ I, ContinuousAt γ t ∧ ∀ e : Chart n X, γ t ∈ e.val.source →
      HasDerivAt (e.val ∘ γ) (hw.chartGradient f e (e.val (γ t))) t)
    (hδ : hw.IsGradientCurveOn f δ J) {t : ℝ} (ht : t ∈ I ∩ J) (he : γ t = δ t) :
    EqOn γ δ (I ∩ J) := by
  have h : hw.IsGradientCurveOn f γ I := hγ
  exact (h.mono inter_subset_left).eqOn (hδ.mono inter_subset_right) (hI.inter hJ)
    (hcI.inter hcJ).isPreconnected ht he

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hasDerivAt_gradient_change
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.IsGradientCurveOn
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.IsGradientCurveOn.mono
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.IsGradientCurveOn.eventuallyEq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.IsGradientCurveOn.eqOn
