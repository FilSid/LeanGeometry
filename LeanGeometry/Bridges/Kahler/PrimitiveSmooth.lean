module

public import LeanGeometry.Geometry.Kahler.GradientTrajectory
public import LeanGeometry.Geometry.Complex.RealModel
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import LeanGeometry.Geometry.Kahler.GradientField
import LeanGeometry.Geometry.Kahler.GradientVelocity
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Smoothness of the primitive of a complete gradient flow

Uniqueness identifies the given flow with the smooth flow of its
gradient field. Integration in time then gives a smooth potential on
the original manifold at each finite time.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Bundle IsManifold Set Filter MeasureTheory DifferentialGeometry.Analysis.ODE
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Every global flow with the gradient velocity is jointly smooth. -/
theorem contMDiff_gradient_flow (hw : IsPositiveForm w) (f : FunR) (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ) :
    ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ) := by
  let v := hw.scaledGradientField (ContMDiffMap.const 1) f
  have hv (x : X) : v x = (euclideanModelEquiv n
      (hw.chartGradient f (achart V x) (chartAt V x x)) : TangentSpace J x) := by
    rw [show v x = _ from hw.scaledGradientField_apply (ContMDiffMap.const 1) f x,
      show (ContMDiffMap.const 1 : FunR) x = 1 from rfl, one_smul]
  have hi (x : X) : IsMIntegralCurve (I := J) (fun t ↦ Φ t x) v := by
    intro t
    rw [hv]
    exact hasMFDerivAt_iff_chart_velocity.mpr
      ⟨(hγ x t trivial).1, (hγ x t trivial).2 (achart V (Φ t x)) (mem_chart_source _ _)⟩
  have hc (x : X) : ∃ γ : ℝ → X, γ 0 = x ∧ IsMIntegralCurve (I := J) γ v :=
    ⟨_,Φ.map_zero_apply x,hi x⟩
  have he : Function.uncurry Φ = (fun p : ℝ × X ↦ curveAt v hc p.2 p.1) := by
    funext p
    exact congrFun (integralCurve_eq_of_agree (t₀ := 0) v (v.contMDiff.of_le (by simp))
      (hi p.2) (curveAt_integralCurve v hc p.2)
      ((Φ.map_zero_apply p.2).trans (curveAt_zero v hc p.2).symm)) p.1
  rw [he]
  exact contMDiff_globalFlow_joint_of_complete (I := J) v v.contMDiff hc

/-- Finite time integration along the given flow is smooth at every
point, with no compactness hypothesis on the manifold. -/
theorem contMDiff_gradient_primitive (hw : IsPositiveForm w) (f : FunR) (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ) (s b c : ℝ) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) ∞ (fun x ↦ c * ∫ t in 0..s, f (Φ t x) + b) := by
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  have hs := hw.contMDiff_gradient_flow f Φ hγ
  have hf : ContMDiff J 𝓘(ℝ) ∞ f := by
    intro x
    rw [realEuclideanModel, ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_left]
    exact f.contMDiff x
  intro x
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  let g := fun z t ↦ f (Φ t (e.val.symm z)) + b
  have hg : ContDiffOn ℝ ∞ (Function.uncurry g) (e.val.target ×ˢ uIcc 0 s) := by
    rintro ⟨z,t⟩ ⟨hz,_⟩
    have he : ContMDiffAt 𝓘(ℝ, V) J ∞ e.val.symm z := by
      rw [realEuclideanModel, ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_right]
      exact contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas e.property) hz
    have hfst : ContMDiffAt 𝓘(ℝ, V × ℝ) 𝓘(ℝ, V) ∞ Prod.fst (z,t) :=
      contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
    have hsnd : ContMDiffAt 𝓘(ℝ, V × ℝ) 𝓘(ℝ) ∞ Prod.snd (z,t) :=
      contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
    have h := hsnd.prodMk (he.comp (z,t) hfst)
    exact ((contMDiffAt_iff_contDiffAt.mp ((hf _).comp (z,t) ((hs _).comp (z,t) h))).add
      contDiffAt_const).contDiffWithinAt
  have hi := ContDiffOn.parametric_intervalIntegral (f := g) (n := ⊤) (μ := MeasureTheory.volume)
    e.val.open_target hg
  have hc : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ) ∞ (fun z ↦ c * ∫ t in 0..s, g z t) (e.val x) :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.mul
      (hi.contDiffAt (e.val.open_target.mem_nhds (e.val.map_source hx))))
  have he : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ e.val x :=
    contMDiffAt_of_mem_maximalAtlas (subset_maximalAtlas e.property) hx
  refine (hc.comp x he).congr_of_eventuallyEq ?_
  filter_upwards [e.val.open_source.eventually_mem hx] with y hy
  simp only [Function.comp_apply,g,e.val.left_inv hy]

end LeanGeometry.Kahler.IsPositiveForm
