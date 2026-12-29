module

public import LeanGeometry.Geometry.Kahler.GradientTrajectory
public import LeanGeometry.Geometry.Kahler.RicciShrinker
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import LeanGeometry.Geometry.Kahler.GradientField
import LeanGeometry.Geometry.Kahler.GradientHolomorphic
import LeanGeometry.Geometry.Kahler.GradientVelocity
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Flow of a complete holomorphic gradient

Given global integral curves, smooth dependence
on the two variables comes from completeness of this vector field.
The linearized equation supplies complex regularity of every time map.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Bundle IsManifold Set DifferentialGeometry.Analysis.ODE
open scoped Manifold ContDiff

/-- On a finite-dimensional real manifold, global trajectories of a
smooth vector field determine a jointly smooth flow. -/
theorem exists_contMDiff_flow_of_complete {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x : M ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hcomp : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v) :
    ∃ Φ : Flow ℝ M, ContMDiff (𝓘(ℝ).prod I) I ∞ (Function.uncurry Φ) ∧
      ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) v := by
  have hsm := contMDiff_globalFlow_joint_of_complete v hv hcomp
  let Φ : Flow ℝ M := {
    toFun := fun t x ↦ curveAt v hcomp x t
    cont' := hsm.continuous
    map_zero' := curveAt_zero v hcomp
    map_add' := fun t s x ↦ by
      rw [add_comm t s]
      exact curveAt_add v (hv.of_le (by simp)) hcomp x s t }
  exact ⟨Φ, hsm, curveAt_integralCurve v hcomp⟩

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Jointly smooth time maps in the real model are jointly smooth
in the underlying real coordinates of every holomorphic chart. -/
theorem contDiffAt_flow_in_charts {Φ : Flow ℝ X}
    (hs : ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ))
    (e q : Chart n X) (z : V) (t : ℝ) (hz : z ∈ e.val.target)
    (hx : Φ t (e.val.symm z) ∈ q.val.source) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun s ↦ q.val ∘ Φ s ∘ e.val.symm)) (t,z) := by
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
  exact contMDiffAt_iff_contDiffAt.mp (hq.comp (t,z) ((hs _).comp (t,z) h))

/-- Global integral curves of a holomorphic gradient assemble to a
jointly smooth real flow with holomorphic time maps. -/
theorem IsPositiveForm.exists_gradient_flow_of_complete [T3Space X] (hw : IsPositiveForm w)
    (f : FunR)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (hcurve : ∀ x : X, ∃ γ : ℝ → X, γ 0 = x ∧ hw.IsGradientCurveOn f γ univ) :
    ∃ Φ : Flow ℝ X, ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ) ∧
      (∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
        let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
        ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z) := by
  let v := hw.scaledGradientField (ContMDiffMap.const 1) f
  have hv (x : X) : v x = (euclideanModelEquiv n
      (hw.chartGradient f (achart V x) (chartAt V x x)) : TangentSpace J x) := by
    rw [show v x = _ from hw.scaledGradientField_apply (ContMDiffMap.const 1) f x,
      show (ContMDiffMap.const 1 : FunR) x = 1 from rfl, one_smul]
  have hcomp (x : X) : ∃ γ : ℝ → X, γ 0 = x ∧ IsMIntegralCurve (I := J) γ v := by
    obtain ⟨γ,h0,hγ⟩ := hcurve x
    refine ⟨γ,h0,fun t ↦ ?_⟩
    rw [hv]
    exact hasMFDerivAt_iff_chart_velocity.mpr
      ⟨(hγ t trivial).1, (hγ t trivial).2 (achart V (γ t)) (mem_chart_source _ _)⟩
  obtain ⟨Φ,hsm,hi⟩ := exists_contMDiff_flow_of_complete v v.contMDiff hcomp
  have hγ (x : X) : hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ := by
    intro t _
    have h := hi x t
    rw [hv] at h
    obtain ⟨hc,hd⟩ := hasMFDerivAt_iff_chart_velocity.mp h
    exact ⟨hc,fun e he ↦ hw.hasDerivAt_gradient_change f _ (achart V (Φ t x)) e
      (mem_chart_source _ _) he hc hd⟩
  have hd (e q : Chart n X) (z : V) (t : ℝ) (hz : z ∈ e.val.target)
      (hq : Φ t (e.val.symm z) ∈ q.val.source) :
      ContDiffAt ℝ 2 (Function.uncurry (fun s ↦ q.val ∘ Φ s ∘ e.val.symm)) (t,z) :=
    (contDiffAt_flow_in_charts hsm e q z t hz hq).of_le (by simp)
  refine ⟨Φ,hsm,hγ,fun t e q z hz hq ↦ ⟨?_,hd e q z t hz hq⟩⟩
  exact hw.contDiffAt_gradient_flow f Φ Φ.map_zero_apply
    (fun t ↦ Φ.continuous continuous_const continuous_id) hγ ha hd e q t hz hq

end LeanGeometry.Kahler
