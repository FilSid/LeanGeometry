module

public import LeanGeometry.Bridges.Kahler.ShrinkerProper
public import LeanGeometry.Topology.ShrinkerCoverTopology
import LeanGeometry.Bridges.Kahler.ShrinkerCover
import LeanGeometry.Bridges.Kahler.ShrinkerScalarNonneg
import TauCeti.AlgebraicTopology.UniversalCover.Covering
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.SeparatedMap

/-! # Proper potentials and finite covers of Kähler shrinkers

Scalar nonnegativity applies to the complete lifted shrinker on each connected cover.
Thus the pullback of the original potential is proper, so every fiber is finite.
The fiber of the universal cover at its basepoint gives finiteness of the fundamental group.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

/-- The original potential of a complete connected Kähler shrinker is proper. -/
theorem isProperMap_potential [PreconnectedSpace X] (hs : IsKahlerRicciShrinker w f a) :
    IsProperMap f :=
  hs.isProperMap hs.scalar_nonneg

/-- The potential is bounded below without fixing its additive constant. -/
theorem bddBelow_range_potential [PreconnectedSpace X] (hs : IsKahlerRicciShrinker w f a) :
    BddBelow (Set.range f) := by
  obtain ⟨b, hb, -⟩ := hs.exists_positive_shift hs.scalar_nonneg
  refine ⟨-b, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact neg_le_iff_add_nonneg.mpr (hb x).le

/-- All sublevels of the original potential are compact. -/
theorem isCompact_sublevel_potential [PreconnectedSpace X] (hs : IsKahlerRicciShrinker w f a)
    (t : ℝ) : IsCompact {x | f x ≤ t} :=
  hs.isCompact_sublevel hs.scalar_nonneg t

variable {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] {p : Y → X}

/-- The potential pulled back to any connected covering space is proper. -/
theorem isProperMap_comp_cover (hs : IsKahlerRicciShrinker w f a) (hp : IsCoveringMap p) :
    IsProperMap (f ∘ p) := by
  let : ChartedSpace (Fin n → ℂ) Y := hp.isLocalHomeomorph.chartedSpaceComap
  let : IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y := hp.isLocalHomeomorph.isManifold_chartedSpaceComap
  let : T2Space Y := hp.t2Space
  let : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (Fin n → ℂ) Y
  exact (hs.lift_cover hp).isProperMap_potential

/-- Every connected covering of a complete Kähler shrinker is proper. -/
theorem isProperMap_cover (hs : IsKahlerRicciShrinker w f a) (hp : IsCoveringMap p) :
    IsProperMap p :=
  isProperMap_of_comp_of_t2 hp.continuous f.contMDiff.continuous (hs.isProperMap_comp_cover hp)

/-- Every connected covering of a complete Kähler shrinker has finite fibers. -/
theorem finite_fiber (hs : IsKahlerRicciShrinker w f a) (hp : IsCoveringMap p) (x : X) :
    Finite (p ⁻¹' {x}) :=
  finite_fiber_of_isProperMap_comp hp (hs.isProperMap_comp_cover hp) x

/-- The fundamental group of a complete Kähler shrinker is finite at every basepoint. -/
theorem finite_fundamentalGroup (hs : IsKahlerRicciShrinker w f a) (x : X) :
    Finite (FundamentalGroup X x) := by
  let I := modelWithCornersSelf ℝ (Fin n → ℂ)
  let := I.locallyPathConnectedSpace_of_chartedSpace X
  let := I.semilocallySimplyConnectedSpace X
  exact (TauCeti.UniversalCover.fiberEquivFundamentalGroup x).finite_iff.mp
    (hs.finite_fiber (TauCeti.UniversalCover.isCoveringMap x) x)

end LeanGeometry.Kahler.IsKahlerRicciShrinker
