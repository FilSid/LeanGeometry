module

public import LeanGeometry.Geometry.Kahler.HolomorphicFlowGenerator
import LeanGeometry.Geometry.Kahler.GradientVelocity
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport

/-! # Joint smoothness of a continuous holomorphic flow

Every orbit integrates the real tangent section of the holomorphic
generator. Uniqueness identifies the original continuous action with
the smooth ODE flow.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Bundle DifferentialGeometry.Analysis.ODE
open scoped ContDiff Manifold

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)
local notation "J" => realEuclideanModel n

/-- Holomorphicity of the time maps of a continuous real flow implies
joint real smoothness on time and space. -/
theorem contMDiff_of_holomorphic_flow [T2Space X] (Φ : Flow ℝ X)
    (hh : ∀ t, ContMDiff M M ω (Φ t)) :
    ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ) := by
  obtain ⟨η,hη,_,hd⟩ := exists_holomorphic_flow_generator Φ hh
  let v := hη.sectionOfField
  have hi (x : X) : IsMIntegralCurve (I := J) (fun t ↦ Φ t x) v := by
    intro t
    have hc : Continuous (fun s ↦ Φ s x) := Φ.continuous continuous_id continuous_const
    rw [show v (Φ t x) = _ from hη.sectionOfField_apply (Φ t x)]
    exact hasMFDerivAt_iff_chart_velocity.mpr
      ⟨hc.continuousAt, hd x t (achart V (Φ t x)) (mem_chart_source _ _)⟩
  have hc (x : X) : ∃ γ : ℝ → X, γ 0 = x ∧ IsMIntegralCurve (I := J) γ v :=
    ⟨_,Φ.map_zero_apply x,hi x⟩
  have he : Function.uncurry Φ = (fun p : ℝ × X ↦ curveAt v hc p.2 p.1) := by
    funext p
    exact congrFun (integralCurve_eq_of_agree (t₀ := 0) v (v.contMDiff.of_le (by simp))
      (hi p.2) (curveAt_integralCurve v hc p.2)
      ((Φ.map_zero_apply p.2).trans (curveAt_zero v hc p.2).symm)) p.1
  rw [he]
  exact contMDiff_globalFlow_joint_of_complete (I := J) v v.contMDiff hc

end LeanGeometry.Kahler
