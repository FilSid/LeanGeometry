module

public import LeanGeometry.Geometry.Kahler.RotatedGradientTrajectory
public import LeanGeometry.Geometry.Complex.RealModel
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Maps.Proper.Basic
import LeanGeometry.Bridges.Kahler.CompleteGradientFlow
import LeanGeometry.Geometry.Kahler.GradientHolomorphic
import LeanGeometry.Geometry.Kahler.GradientVelocity
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Complete flows of rotated gradients

A cutoff pulled back from a compact interval of the potential supplies
a compactly supported field. Its trajectories stay in a level of the
potential, so choosing the cutoff equal to one on that level gives
complete trajectories for the original field.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Bundle Set Complex DifferentialGeometry.Analysis.ODE
open scoped ContDiff Manifold

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Properness of the potential gives global trajectories of its rotated
gradient on any Kähler manifold. -/
theorem IsPositiveForm.exists_global_rotated_gradient_curve (hw : IsPositiveForm w) (f : FunR)
    (hp : IsProperMap f) (x : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ hw.IsRotatedGradientCurveOn f γ univ := by
  let b : ContDiffBump (f x) := ⟨1, 2, by norm_num, by norm_num⟩
  let χ : FunR := ⟨b ∘ f, b.contDiff.comp_contMDiff f.contMDiff⟩
  let hZ := hw.isSmoothChartField_scaled_rotated_gradient f χ
  let v := hZ.sectionOfField
  have hv (y : X) : v y = (euclideanModelEquiv n
      (χ y • (I • hw.chartGradient f (achart V y) (chartAt V y y))) : TangentSpace J y) := by
    rw [hZ.sectionOfField_apply]
    exact congrArg (fun p : X ↦ (euclideanModelEquiv n
      (χ p • (I • hw.chartGradient f (achart V y) (chartAt V y y))) : TangentSpace J y))
      ((chartAt V y).left_inv (mem_chart_source V y))
  have hK : IsCompact (tsupport v) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hp.isCompact_preimage (isCompact_closedBall (f x) b.rOut)) ?_
    intro y hy
    by_contra h
    have hb : b (f y) = 0 := b.zero_of_le_dist (le_of_lt (not_le.mp h))
    exact hy (by rw [hv, show χ y = 0 from hb, zero_smul, map_zero])
  obtain ⟨γ,h₀,hγ⟩ := exists_globalIntegralCurve_of_compactSupport v v.contMDiff hK x
  have h (t : ℝ) : ContinuousAt γ t ∧ HasDerivAt (chartAt V (γ t) ∘ γ)
      (χ (γ t) • (I • hw.chartGradient f (achart V (γ t)) (chartAt V (γ t) (γ t)))) t := by
    have ht := hγ t
    rw [hv] at ht
    exact hasMFDerivAt_iff_chart_velocity.mp ht
  have hd (t : ℝ) : HasDerivAt (f ∘ γ) 0 t :=
    hw.hasDerivAt_potential_of_scaled_rotated_gradient f γ (achart V (γ t))
      (mem_chart_source V (γ t)) (h t).1 (h t).2
  have he (t : ℝ) : f (γ t) = f x := by
    rw [← h₀]
    exact is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt) (fun u ↦ (hd u).deriv) t 0
  have hχ (t : ℝ) : χ (γ t) = 1 := by
    change b (f (γ t)) = 1
    rw [he]
    exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  refine ⟨γ,h₀,fun t _ ↦ ⟨(h t).1,fun e ht ↦ ?_⟩⟩
  have hv' := hw.hasDerivAt_rotated_gradient_change f γ (achart V (γ t)) e
    (mem_chart_source V (γ t)) ht (h t).1 (h t).2
  simpa only [hχ t, one_smul] using hv'

/-- Complete rotated-gradient trajectories assemble to a jointly smooth flow. -/
theorem IsPositiveForm.exists_contMDiff_rotated_gradient_flow_of_complete
    (hw : IsPositiveForm w) (f : FunR)
    (hcurve : ∀ x : X, ∃ γ : ℝ → X, γ 0 = x ∧ hw.IsRotatedGradientCurveOn f γ univ) :
    ∃ Φ : Flow ℝ X, ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ) ∧
      ∀ x, hw.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ := by
  let hZ := hw.isSmoothChartField_scaled_rotated_gradient f (ContMDiffMap.const 1)
  let v := hZ.sectionOfField
  have hv (x : X) : v x = (euclideanModelEquiv n
      (I • hw.chartGradient f (achart V x) (chartAt V x x)) : TangentSpace J x) := by
    rw [hZ.sectionOfField_apply]
    exact congrArg (euclideanModelEquiv n) (one_smul ℝ _)
  have hcomp (x : X) : ∃ γ : ℝ → X, γ 0 = x ∧ IsMIntegralCurve (I := J) γ v := by
    obtain ⟨γ,h₀,hγ⟩ := hcurve x
    refine ⟨γ,h₀,fun t ↦ ?_⟩
    rw [hv]
    exact hasMFDerivAt_iff_chart_velocity.mpr
      ⟨(hγ t trivial).1, (hγ t trivial).2 (achart V (γ t)) (mem_chart_source V (γ t))⟩
  obtain ⟨Φ,hsm,hi⟩ := exists_contMDiff_flow_of_complete v v.contMDiff hcomp
  refine ⟨Φ,hsm,fun x t _ ↦ ?_⟩
  have h := hi x t
  rw [hv] at h
  obtain ⟨hc,hd⟩ := hasMFDerivAt_iff_chart_velocity.mp h
  refine ⟨hc,fun e he ↦ ?_⟩
  have hv' := hw.hasDerivAt_rotated_gradient_change f (fun u ↦ Φ u x)
    (achart V (Φ t x)) e (c := 1) (mem_chart_source V (Φ t x)) he hc
    (by
      change HasDerivAt (chartAt V (Φ t x) ∘ fun u ↦ Φ u x)
        ((1 : ℝ) • (I • hw.chartGradient f (achart V (Φ t x)) (chartAt V (Φ t x) (Φ t x)))) t
      rw [one_smul]
      exact hd)
  simpa only [one_smul] using hv'

/-- The time maps of the complete rotated gradient of a proper potential
are holomorphic when the chart gradient is holomorphic. -/
theorem IsPositiveForm.exists_rotated_gradient_flow (hw : IsPositiveForm w) (f : FunR)
    (hp : IsProperMap f)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z) :
    ∃ Φ : Flow ℝ X, ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ) ∧
      (∀ x, hw.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      ∀ t, ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V) ω (Φ t) := by
  obtain ⟨Φ,hsm,hγ⟩ := hw.exists_contMDiff_rotated_gradient_flow_of_complete f
    (hw.exists_global_rotated_gradient_curve f hp)
  refine ⟨Φ,hsm,hγ,?_⟩
  exact contMDiff_flow_of_chart_velocity (fun e z ↦ I • hw.chartGradient f e z) Φ
    Φ.map_zero_apply (fun t ↦ Φ.continuous continuous_const continuous_id)
    (fun x t ↦ hγ x t trivial)
    (fun e z hz ↦ (contDiffAt_const (c := I)).smul (ha e z hz))
    (fun e q z t hz hq ↦ (contDiffAt_flow_in_charts hsm e q z t hz hq).of_le (by simp))

end LeanGeometry.Kahler
