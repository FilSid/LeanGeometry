module

public import LeanGeometry.Geometry.Kahler.RicciShrinker
import LeanGeometry.Topology.Paracompact
import Mathlib.Topology.EMetricSpace.Paracompact

/-! # Countability for preconnected Kähler manifolds with a complete metric -/

public section
namespace LeanGeometry.Kahler

open KAWA Bundle
open scoped ContDiff Manifold
attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n

/-- The given metric supplies paracompactness. Connectedness and local
compactness then give a countable compact cover, without a countability axiom. -/
theorem IsCompleteMetric.sigmaCompactSpace (h : IsCompleteMetric w) : SigmaCompactSpace X := by
  obtain ⟨g, -, -⟩ := h
  let : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace J : X → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace X := EMetricSpace.ofRiemannianMetric J X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Fin n → ℂ) X
  exact sigmaCompactSpace_of_preconnected_paracompact X

end LeanGeometry.Kahler
