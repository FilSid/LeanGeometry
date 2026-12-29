module

public import LeanGeometry.Geometry.Kahler.GradientComplete
public import Mathlib.Dynamics.Flow
import LeanGeometry.Bridges.Kahler.CompleteGradientFlow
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
        ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z) :=
  hs.positive.exists_gradient_flow_of_complete f hs.holomorphic (hs.exists_global_gradient_curve hR)

end LeanGeometry.Kahler
