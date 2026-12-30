module

public import LeanGeometry.Bridges.Kahler.ShrinkerKillingGradient
public import LeanGeometry.Bridges.Kahler.ShrinkerKillingMetric
public import LeanGeometry.Topology.IsometricFlowClosure
import LeanGeometry.Bridges.Kahler.CompleteGradientFlow
import LeanGeometry.Bridges.Kahler.RotatedGradientFlow
import LeanGeometry.Bridges.Kahler.ShrinkerProper
import LeanGeometry.Bridges.Kahler.ShrinkerScalarNonneg
import LeanGeometry.Geometry.Kahler.GradientHolomorphic
import Mathlib.Tactic.Linarith

/-! # Complete holomorphic flows of a shrinking Kähler soliton

The gradient flow needed for Xu–Zhang's descent is defined for all real
times. The rotated gradient generates holomorphic isometries of the same
metric. Its closure in the isometry group is compact and preserves the
potential as in Sun–Zhang §3. Neither flow requires a sign on Ricci.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Bundle Set
open scoped ContDiff Manifold

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ, V)
local notation "J" => realEuclideanModel n

/-- The gradient of the shrinker potential generates a jointly smooth
flow with holomorphic time maps for all real times. -/
theorem exists_holomorphic_gradient_flow (hs : IsKahlerRicciShrinker w f a) :
    ∃ Φ : Flow ℝ X, ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ) ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      ∀ t, ContMDiff I I ω (Φ t) := by
  obtain ⟨C,hC⟩ := hs.positive.hamilton_identity hs.equation hs.holomorphic
  have hb (x : X) : hs.positive.gradientSq f x ≤ 2 * a * f x + C := by
    linarith only [hC x, hs.scalar_nonneg x]
  obtain ⟨Φ,hsm,hγ,hreg⟩ := hs.positive.exists_gradient_flow_of_complete f hs.holomorphic
    (hs.positive.exists_global_gradient_curve_of_gradientSq_le hs.complete f
      (mul_nonneg zero_le_two hs.scale_pos.le) hb)
  refine ⟨Φ,hsm,hγ,?_⟩
  exact contMDiff_flow_of_chart_velocity (hs.positive.chartGradient f) Φ
    Φ.map_zero_apply Φ.continuous_toFun (fun x t ↦ hγ x t trivial) hs.holomorphic
    (fun e q z t hz hq ↦ (hreg t e q z hz hq).2)

/-- The complete rotated gradient flow is holomorphic and isometric for
the Riemannian distance of the shrinker. Its compact group closure
preserves the given potential, without an additive normalization. -/
theorem exists_isometric_rotated_gradient_flow (hs : IsKahlerRicciShrinker w f a) :
    letI := hs.positive.toEMetricSpace
    ∃ (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t)),
      ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ) ∧
      (∀ x, hs.positive.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ t, ContMDiff I I ω (Φ t)) ∧ CompactSpace (isometricFlowClosure Φ hi) ∧
      ∀ (g : isometricFlowClosure Φ hi) x, f (g • x) = f x := by
  let := hs.positive.toEMetricSpace
  have hp := hs.isProperMap hs.scalar_nonneg
  obtain ⟨Φ,hsm,hγ,hh⟩ := hs.positive.exists_rotated_gradient_flow f hp hs.holomorphic
  have hi : ∀ t, Isometry (Φ t) := hs.positive.isometry_rotated_gradient_flow
    (realMetricOfPositive w hs.positive) (realMetricOfPositive_inner w hs.positive) f Φ hγ hsm hh
  have he (t : ℝ) (x : X) : f (Φ t x) = f x := by
    simpa only [Φ.map_zero_apply] using (hγ x).potential_eq t 0
  exact ⟨Φ,hi,hsm,hγ,hh,
    isometricFlowClosure.compactSpace_of_isCompact_fiber Φ hi (f := f)
      (fun _ ↦ hp.isCompact_preimage isCompact_singleton) he,
    isometricFlowClosure.invariant Φ hi (f := f) f.2.continuous he⟩

end LeanGeometry.Kahler.IsKahlerRicciShrinker
