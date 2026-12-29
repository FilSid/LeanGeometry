module

public import LeanGeometry.Geometry.Kahler.ShrinkerRealSpeed
public import Mathlib.Topology.Maps.Proper.Basic
import LeanGeometry.Bridges.Kahler.RealModel
import LeanGeometry.Bridges.Kahler.ShrinkerRealSoliton
import LeanGeometry.Bridges.Kahler.ShrinkerRealProper
import LeanGeometry.Bridges.Kahler.ShrinkerCountable
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Separation.Connected

/-! # Properness of the Kähler shrinker potential

The complete metric in the shrinker definition supplies paracompactness
and the minimizing geodesics. Scalar nonnegativity supplies a shift of
the potential with the Hamilton bound.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Bundle DifferentialGeometry DifferentialGeometry.Geometry
open scoped ContDiff Manifold

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n

/-- A complete gradient Kähler shrinker with nonnegative scalar curvature
has proper real potential. -/
theorem IsKahlerRicciShrinker.isProperMap (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ x, 0 ≤ hs.positive.scalar x) : IsProperMap f := by
  rcases isEmpty_or_nonempty X with h | h
  · exact f.2.continuous.isProperMap
  let : ConnectedSpace X := ⟨h⟩
  by_cases hzero : n = 0
  · subst n
    let : DiscreteTopology X := ChartedSpace.discreteTopology (Fin 0 → ℂ) X
    let : Subsingleton X := PreconnectedSpace.trivial_of_discrete
    exact f.2.continuous.isProperMap
  let : NeZero n := ⟨hzero⟩
  let : NeZero (Module.finrank ℝ E) := realEuclideanModel_finrank_ne_zero n
  obtain ⟨b, hp, hb⟩ := hs.exists_positive_shift hR
  obtain ⟨g, hg, hc⟩ := hs.complete
  let := hs.complete.sigmaCompactSpace
  have hcomp : RiemannianMetricComplete g := ⟨hc⟩
  refine isProperMap_of_real_shrinker hcomp (smoothRealModelEquiv f).contMDiff
    hs.scale_pos hp (fun x v ↦ hs.real_equation hg x v v) ?_
  rw [hg]
  exact hb

/-- Each sublevel of the original potential is compact. This does not
require an additive normalization of the function. -/
theorem IsKahlerRicciShrinker.isCompact_sublevel (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ x, 0 ≤ hs.positive.scalar x) (t : ℝ) : IsCompact {x | f x ≤ t} := by
  obtain ⟨b, hp, -⟩ := hs.exists_positive_shift hR
  have he : {x | f x ≤ t} = f ⁻¹' Set.Icc (-b) t := by
    ext x
    exact ⟨fun hx ↦ ⟨by linarith only [hp x], hx⟩, fun hx ↦ hx.2⟩
  rw [he]
  exact (hs.isProperMap hR).isCompact_preimage isCompact_Icc

end LeanGeometry.Kahler
