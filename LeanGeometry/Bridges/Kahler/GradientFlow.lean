module

public import LeanGeometry.Geometry.Kahler.GradientComplete
public import Mathlib.Dynamics.Flow
import LeanGeometry.Geometry.Kahler.GradientField
import LeanGeometry.Geometry.Kahler.GradientHolomorphic
import LeanGeometry.Geometry.Kahler.GradientVelocity
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Holomorphic gradient flow of a complete shrinker with nonnegative Ricci

The length metric controls the global integral curves. Smooth dependence
on the two variables comes from completeness of this vector field.
The linearized equation supplies complex regularity of every time map.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Bundle IsManifold Set DifferentialGeometry.Analysis.ODE
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem flow_in_charts {Φ : Flow ℝ X}
    (hs : ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ))
    (e q : Chart n X) (z : V) (t : ℝ) (hz : z ∈ e.val.target)
    (hx : Φ t (e.val.symm z) ∈ q.val.source) :
    ContDiffAt ℝ 2 (Function.uncurry (fun s ↦ q.val ∘ Φ s ∘ e.val.symm)) (t,z) := by
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  have he : ContMDiffAt 𝓘(ℝ, V) J ∞ e.val.symm z := by
    rw [realEuclideanModel, ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_right]
    exact contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas e.property) hz
  have hq : ContMDiffAt J 𝓘(ℝ, V) ∞ q.val (Φ t (e.val.symm z)) := by
    rw [realEuclideanModel, ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_left]
    exact contMDiffAt_of_mem_maximalAtlas (subset_maximalAtlas q.property) hx
  have hfst : ContMDiffAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ) ∞ Prod.fst (t,z) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, V) ∞ Prod.snd (t,z) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  have h := hfst.prodMk (he.comp (t,z) hsnd)
  exact (contMDiffAt_iff_contDiffAt.mp (hq.comp (t,z) ((hs _).comp (t,z) h))).of_le (by simp)

/-- Construct one real-time flow with joint regularity, the gradient
velocity in every chart and holomorphic slices, at the given scale. -/
theorem IsKahlerRicciShrinker.exists_gradient_flow [T3Space X] [PreconnectedSpace X]
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ Φ : Flow ℝ X, ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ) ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
        let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
        ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z) := by
  let hw := hs.positive
  let v := hw.scaledGradientField (ContMDiffMap.const 1) f
  have hv (x : X) : v x = (euclideanModelEquiv n
      (hw.chartGradient f (achart V x) (chartAt V x x)) : TangentSpace J x) := by
    rw [show v x = _ from hw.scaledGradientField_apply (ContMDiffMap.const 1) f x,
      show (ContMDiffMap.const 1 : FunR) x = 1 from rfl, one_smul]
  have hcomp (x : X) : ∃ γ : ℝ → X, γ 0 = x ∧ IsMIntegralCurve (I := J) γ v := by
    obtain ⟨γ,h0,hγ⟩ := hs.exists_global_gradient_curve hR x
    refine ⟨γ,h0,fun t ↦ ?_⟩
    rw [hv]
    exact hasMFDerivAt_iff_chart_velocity.mpr
      ⟨(hγ t trivial).1, (hγ t trivial).2 (achart V (γ t)) (mem_chart_source _ _)⟩
  have hsm := contMDiff_globalFlow_joint_of_complete (I := J) v v.contMDiff hcomp
  let Φ : Flow ℝ X := {
    toFun := fun t x ↦ curveAt v hcomp x t
    cont' := hsm.continuous
    map_zero' := curveAt_zero v hcomp
    map_add' := fun t s x ↦ by
      rw [add_comm t s]
      exact curveAt_add v (v.contMDiff.of_le (by simp)) hcomp x s t }
  have hγ (x : X) : hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ := by
    intro t _
    have h := curveAt_integralCurve v hcomp x t
    rw [hv] at h
    obtain ⟨hc,hd⟩ := hasMFDerivAt_iff_chart_velocity.mp h
    exact ⟨hc,fun e he ↦ hw.hasDerivAt_gradient_change f _ (achart V (Φ t x)) e
      (mem_chart_source _ _) he hc hd⟩
  have hd := flow_in_charts (Φ := Φ) hsm
  refine ⟨Φ,hsm,hγ,fun t e q z hz hq ↦ ⟨?_,hd e q z t hz hq⟩⟩
  exact hw.contDiffAt_gradient_flow f Φ Φ.map_zero_apply
    (fun t ↦ Φ.continuous continuous_const continuous_id) hγ hs.holomorphic hd e q t hz hq

end LeanGeometry.Kahler
